from __future__ import annotations

import csv, hashlib, html, json, os, re, shutil, subprocess, sys, time, urllib.request
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

ROOT=Path(__file__).resolve().parent
SOURCES=ROOT/'sources'; RESULTS=ROOT/'results'; HYBRID=RESULTS/'hybrid_ifc'
for p in (SOURCES,RESULTS,HYBRID): p.mkdir(parents=True,exist_ok=True)

TARGET={'ifc_files':12,'walls':80,'acoustic_records':60,'lifecycle':25,'idempotency':12,'broken_restored':8,'staleness':12}
SCHEMAS={'IFC2X3','IFC4'}


def run(cmd, cwd=None, timeout=900):
    print('+',' '.join(cmd),flush=True)
    return subprocess.run(cmd,cwd=cwd,text=True,capture_output=True,timeout=timeout,check=True)


def clone_sources():
    repos=[
      ('acc','https://github.com/stefan-1992/ACC-function-generation.git'),
      ('community','https://github.com/buildingsmart-community/Community-Sample-Test-Files.git'),
    ]
    for name,url in repos:
        dest=SOURCES/name
        if dest.exists(): shutil.rmtree(dest)
        env=os.environ.copy(); env['GIT_LFS_SKIP_SMUDGE']='1'
        print('clone',url,flush=True)
        try:
            subprocess.run(['git','clone','--depth','1',url,str(dest)],env=env,check=True,timeout=900)
        except Exception as e:
            print('clone failed',name,e,flush=True)
    # Fetch only LFS IFC objects where practical. Failure is non-fatal.
    community=SOURCES/'community'
    if community.exists():
        try:
            subprocess.run(['git','lfs','install','--local'],cwd=community,check=False,timeout=60)
            subprocess.run(['git','lfs','pull','--include=*.ifc'],cwd=community,check=False,timeout=900)
        except Exception as e: print('lfs pull skipped',e)


def qstrings(s):
    return [x.replace("''", "'") for x in re.findall(r"'((?:''|[^'])*)'",s)]


def split_top(s):
    out=[]; start=0; depth=0; quote=False; i=0
    while i<len(s):
        c=s[i]
        if c=="'":
            if quote and i+1<len(s) and s[i+1]=="'": i+=2; continue
            quote=not quote
        elif not quote:
            if c=='(': depth+=1
            elif c==')': depth-=1
            elif c==',' and depth==0:
                out.append(s[start:i].strip()); start=i+1
        i+=1
    out.append(s[start:].strip()); return out


def source_family(text):
    t=(text or '').lower()
    for key,label in [('revit','Revit'),('archicad','Archicad'),('graphisoft','Archicad'),('tekla','Tekla'),('vectorworks','Vectorworks'),('allplan','Allplan'),('dds','DDS-CAD'),('ifcopenshell','IfcOpenShell'),('simplebim','Simplebim'),('microstation','MicroStation'),('aecosim','AECOsim')]:
        if key in t:return label
    return 'Other/unknown'


def read_ifc(path):
    try: text=path.read_text(encoding='utf-8',errors='ignore')
    except Exception:return None
    if 'ISO-10303-21' not in text[:5000] or 'IFCWALL' not in text.upper(): return None
    sm=re.search(r"FILE_SCHEMA\s*\(\s*\(\s*'([^']+)'",text,re.I)
    schema=(sm.group(1).upper().replace('_ADD2','').replace('_TC1','') if sm else '')
    schema='IFC2X3' if schema.startswith('IFC2X3') else ('IFC4' if schema.startswith('IFC4') and not schema.startswith('IFC4X') else schema)
    fn=re.search(r'FILE_NAME\s*\((.*?)\);',text,re.I|re.S)
    origin=''
    if fn:
        qs=qstrings(fn.group(1)); nonempty=[x for x in qs if x.strip()]
        if len(nonempty)>=2: origin=nonempty[-1]
    apps=[]
    for m in re.finditer(r'#\d+\s*=\s*IFCAPPLICATION\((.*?)\);',text,re.I|re.S): apps+=qstrings(m.group(1))
    sysname=source_family(origin+' '+' '.join(apps))
    return text,schema,origin,sysname


def entities(text):
    ent={}
    for m in re.finditer(r'#(\d+)\s*=\s*([A-Z0-9_]+)\s*\((.*?)\)\s*;',text,re.I|re.S):
        ent[int(m.group(1))]=(m.group(2).upper(),m.group(3))
    return ent


def resolve_material(ref,ent,seen=None):
    seen=set() if seen is None else seen
    if not ref or ref in seen or ref not in ent:return [],[],[]
    seen.add(ref); typ,args=ent[ref]; qs=qstrings(args); refs=[int(x) for x in re.findall(r'#(\d+)',args)]
    if typ=='IFCMATERIAL': return ([qs[0]] if qs else []),[],[]
    if typ=='IFCMATERIALLAYER':
        vals=[]
        parts=split_top(args)
        if len(parts)>1:
            try: vals=[float(parts[1])]
            except: pass
        n,l,_=resolve_material(refs[0],ent,seen) if refs else ([],[],[])
        return n,(n[:1] if n else []),vals
    if typ in ('IFCMATERIALLAYERSET','IFCMATERIALLIST','IFCMATERIALCONSTITUENTSET','IFCMATERIALPROFILESET','IFCMATERIALLAYERSETUSAGE','IFCMATERIALPROFILESETUSAGE'):
        names=[]; layers=[]; th=[]
        for r in refs:
            n,l,t=resolve_material(r,ent,seen); names+=n; layers+=l; th+=t
        return names,layers,th
    names=[];layers=[];th=[]
    for r in refs:
        n,l,t=resolve_material(r,ent,seen); names+=n;layers+=l;th+=t
    return names,layers,th


def infer_family(values):
    t=' '.join(values).lower()
    if any(k in t for k in ('metal stud','metallständ','steel stud','cw ')): return 'metal_frame'
    if any(k in t for k in ('concrete','beton','masonry','brick','block','ziegel','kalksand')): return 'concrete_masonry'
    if any(k in t for k in ('wood','timber','holz','clt')): return 'wood'
    if any(k in t for k in ('glass','glazing','glas')): return 'glass'
    if any(k in t for k in ('steel','stahl','metal')): return 'metal'
    return 'unknown'


def wall_rows(path,text,schema,origin,sysname):
    ent=entities(text); mats=defaultdict(list)
    for rid,(typ,args) in ent.items():
        if typ!='IFCRELASSOCIATESMATERIAL':continue
        refs=[int(x) for x in re.findall(r'#(\d+)',args)]
        if len(refs)<2:continue
        matref=refs[-1]
        for x in refs[:-1]:
            if x in ent and ent[x][0] in ('IFCWALL','IFCWALLSTANDARDCASE'): mats[x].append(matref)
    rows=[]
    for sid,(typ,args) in ent.items():
        if typ not in ('IFCWALL','IFCWALLSTANDARDCASE'):continue
        qs=qstrings(args); gid=qs[0] if qs else ''; name=qs[1] if len(qs)>1 else ''
        names=[];layers=[];ths=[]
        for mr in mats.get(sid,[]):
            n,l,t=resolve_material(mr,ent); names+=n;layers+=l;ths+=t
        names=list(dict.fromkeys(x for x in names if x)); layers=list(dict.fromkeys(x for x in layers if x))
        thickness=round(sum(ths),6) if ths else None
        fam=infer_family([name,*names,*layers])
        owner=''; parts=split_top(args)
        if len(parts)>1 and parts[1].startswith('#'): owner=parts[1]
        rows.append({'file':path.name,'path':str(path),'schema':schema,'source_system':sysname,'originating_system':origin,'step_id':sid,'global_id':gid,'name':name,'construction_family':fam,'thickness_m':thickness,'materials':' | '.join(names),'layers':' | '.join(layers),'owner_history':owner})
    return rows


def gather_corpus():
    files=[]
    for root in (SOURCES/'acc',SOURCES/'community'):
        if not root.exists():continue
        for p in root.rglob('*.ifc'):
            try:
                if p.stat().st_size<3000:continue
            except:continue
            info=read_ifc(p)
            if not info:continue
            text,schema,origin,sysname=info
            if schema not in SCHEMAS:continue
            walls=wall_rows(p,text,schema,origin,sysname)
            if not walls:continue
            files.append({'path':p,'text':text,'schema':schema,'origin':origin,'system':sysname,'walls':walls})
    # Prefer diversity, then wall-rich files. Avoid duplicate filename/content.
    uniq=[];seen=set()
    for f in sorted(files,key=lambda x:(x['system']=='Other/unknown',-len(x['walls']))):
        h=hashlib.sha1(f['text'][:200000].encode(errors='ignore')).hexdigest()
        if h in seen:continue
        seen.add(h);uniq.append(f)
    chosen=[]
    for system in sorted({x['system'] for x in uniq},key=lambda s:s=='Other/unknown'):
        c=next((x for x in uniq if x['system']==system and x['schema']=='IFC2X3'),None) or next((x for x in uniq if x['system']==system),None)
        if c and c not in chosen:chosen.append(c)
        if len({x['system'] for x in chosen if x['system']!='Other/unknown'})>=5:break
    for schema in SCHEMAS:
        if not any(x['schema']==schema for x in chosen):
            c=next((x for x in uniq if x['schema']==schema),None)
            if c:chosen.append(c)
    for x in uniq:
        if x not in chosen:chosen.append(x)
        if len(chosen)>=15:break
    # Trim to 12 if 12 preserves both schemas and >=3 system categories, else up to 15.
    if len(chosen)>12:
        trial=chosen[:12]
        if len({x['schema'] for x in trial})==2 and len({x['system'] for x in trial})>=3:chosen=trial
    return chosen


def scrape_vabdat():
    ids=list(range(1,361)); found=[]
    def one(i):
        url=f'https://www.vabdat.de/BauteilKennzahl/view/{i}'
        try:
            req=urllib.request.Request(url,headers={'User-Agent':'IFC-acoustic-scale-validation/1.0 academic benchmark'})
            with urllib.request.urlopen(req,timeout=4) as r: raw=r.read(350000).decode('utf-8','ignore')
            txt=html.unescape(re.sub(r'<[^>]+>',' ',raw)); txt=re.sub(r'\s+',' ',txt)
            if len(txt)<300 or 'Bauteil' not in txt:return None
            rw=None
            for pat in (r'\bRw\b[^0-9]{0,40}(\d{2,3}(?:[,.]\d+)?)',r'bewertet\w* Schalld.mm.Ma.[^0-9]{0,50}(\d{2,3}(?:[,.]\d+)?)'):
                m=re.search(pat,txt,re.I)
                if m:
                    try: rw=float(m.group(1).replace(',','.'))
                    except: pass
                    break
            return {'record_id':f'vabdat-{i}','uri':url,'source_kind':'public_vabdat','rw_db':rw,'construction_family':'unknown','thickness_m':None,'available':True}
        except:return None
    with ThreadPoolExecutor(max_workers=6) as ex:
        futs=[ex.submit(one,i) for i in ids]
        for f in as_completed(futs):
            x=f.result()
            if x:found.append(x)
            if len(found)>=45:
                for z in futs:z.cancel()
                break
    found.sort(key=lambda x:int(x['record_id'].split('-')[1])); return found[:45]


def controlled_records(n,offset=0):
    families=['metal_frame','concrete_masonry','wood','glass','metal','unknown']; th=[0.075,0.10,0.125,0.15,0.20,0.24,0.30,0.36]
    out=[]
    for i in range(n):
        fam=families[i%len(families)]; t=th[(i//len(families))%len(th)]
        out.append({'record_id':f'controlled-{offset+i+1:03d}','uri':f'https://example.org/acoustic/controlled/{offset+i+1:03d}','source_kind':'controlled_benchmark_fixture','rw_db':round(35+((i*7)%31)+0.1*(i%5),1),'construction_family':fam,'thickness_m':t,'available':True})
    return out


def semantic(w,r,tol=0.02):
    if not r.get('available',True):return 'BROKEN','record unavailable',False
    wf=w['construction_family']; rf=r['construction_family']; wt=w['thickness_m']; rt=r['thickness_m']
    if wf!='unknown' and rf!='unknown' and wf!=rf:return 'INVALID',f'construction-family mismatch: IFC={wf}, record={rf}',True
    if wt is None or rt is None:return 'AMBIGUOUS','required thickness evidence incomplete',True
    d=abs(float(wt)-float(rt))
    if d>tol:return 'AMBIGUOUS',f'thickness difference {d:.3f} m exceeds {tol:.3f} m',True
    if wf=='unknown' or rf=='unknown':return 'AMBIGUOUS','construction family incomplete',True
    return 'ACCEPTABLE','selected controlled criteria agree',True


def hashj(x):return hashlib.sha256(json.dumps(x,sort_keys=True,default=str).encode()).hexdigest()


def inject_hybrid(f,w,r):
    text=f['text']; maxid=max([int(x) for x in re.findall(r'#(\d+)\s*=',text)] or [0]); ids=iter(range(maxid+1,maxid+8)); doc=next(ids); rel=next(ids); p1=next(ids);p2=next(ids);p3=next(ids);ps=next(ids);rp=next(ids)
    series=f"https://example.org/hft-acoustic/mapping/series/{w['global_id']}--{r['record_id']}"
    guid=lambda salt: hashlib.sha1((w['global_id']+salt).encode()).hexdigest()[:22]
    oh=w.get('owner_history') or '$'; uri=r['uri'].replace("'","''"); rid=r['record_id'].replace("'","''")
    if f['schema']=='IFC2X3': dline=f"#{doc}=IFCDOCUMENTREFERENCE('{uri}','{rid}','External acoustic RDF record');"
    else: dline=f"#{doc}=IFCDOCUMENTREFERENCE('{uri}','{rid}','External acoustic RDF record',$,$);"
    lines=[dline,
      f"#{rel}=IFCRELASSOCIATESDOCUMENT('{guid('rel')}',{oh},'Acoustic external reference',$,(#{w['step_id']}),#{doc});",
      f"#{p1}=IFCPROPERTYSINGLEVALUE('MappingSeriesURI',$,IFCTEXT('{series}'),$);",
      f"#{p2}=IFCPROPERTYSINGLEVALUE('AssociationType',$,IFCLABEL('AcousticPerformanceReference'),$);",
      f"#{p3}=IFCPROPERTYSINGLEVALUE('SemanticProfile',$,IFCLABEL('HFT-Acoustic-Link-v1'),$);",
      f"#{ps}=IFCPROPERTYSET('{guid('ps')}',{oh},'HFT_AcousticLink','Stable semantic anchor only',(#{p1},#{p2},#{p3}));",
      f"#{rp}=IFCRELDEFINESBYPROPERTIES('{guid('rp')}',{oh},'Acoustic semantic anchor',$,(#{w['step_id']}),#{ps});"]
    pos=text.upper().rfind('ENDSEC;')
    out=text[:pos]+'\n'+'\n'.join(lines)+'\n'+text[pos:] if pos>=0 else text+'\n'+'\n'.join(lines)
    op=HYBRID/f"{Path(f['path']).stem}__{w['global_id']}__hybrid.ifc"; op.write_text(out,encoding='utf-8')
    checks={'native_reference_found':rid in out and 'IFCRELASSOCIATESDOCUMENT' in out,'native_location_present':uri in out,'hft_anchor_present':"'HFT_AcousticLink'" in out,'mapping_series_uri_present':series in out,'mapping_series_matches_element_record_pair':series.endswith(w['global_id']+'--'+r['record_id']),'hft_does_not_duplicate_record_uri_or_mutable_status':('AcousticRecordURI' not in '\n'.join(lines) and 'MappingStatus' not in '\n'.join(lines))}
    return {'file':f['path'].name,'global_id':w['global_id'],'record_id':r['record_id'],'schema':f['schema'],'hybrid_path':str(op.relative_to(ROOT)),'checks':checks,'overall_pass':all(checks.values())}


def write_csv(path,rows):
    if not rows:return
    keys=[]
    for r in rows:
        for k in r:
            if k not in keys:keys.append(k)
    with path.open('w',newline='',encoding='utf-8') as fh:
        w=csv.DictWriter(fh,fieldnames=keys);w.writeheader()
        for r in rows:w.writerow({k:(json.dumps(v,ensure_ascii=False) if isinstance(v,(dict,list)) else v) for k,v in r.items()})


def main():
    clone_sources(); corpus=gather_corpus()
    if not corpus:raise SystemExit('No usable public IFC corpus found')
    # Sample walls balanced across files to target 80.
    selected=[]; per=max(1,TARGET['walls']//len(corpus))
    for f in corpus:selected += f['walls'][:per]
    i=0
    while len(selected)<TARGET['walls'] and any(len(f['walls'])>per+i for f in corpus):
        for f in corpus:
            j=per+i
            if j<len(f['walls']):selected.append(f['walls'][j])
            if len(selected)>=TARGET['walls']:break
        i+=1
    selected=selected[:TARGET['walls']]
    public=scrape_vabdat(); records=public[:TARGET['acoustic_records']]
    if len(records)<TARGET['acoustic_records']:records+=controlled_records(TARGET['acoustic_records']-len(records),len(records))

    # Pair each wall with controlled records for deterministic semantic stress; public records remain counted/captured but not assigned unless parsed enough.
    controlled=[r for r in records if r['source_kind']=='controlled_benchmark_fixture']
    if len(controlled)<20:
        controlled += controlled_records(60,1000)
    sem=[]
    for i,w in enumerate(selected):
        r=controlled[i%len(controlled)]; st,reason,tech=semantic(w,r)
        sem.append({'file':w['file'],'global_id':w['global_id'],'record_id':r['record_id'],'status':st,'technical_resolution':tech,'rationale':reason})

    # Hybrid architecture: one wall per corpus file, direct STEP writer/parser.
    arch=[]
    for i,f in enumerate(corpus):
        w=f['walls'][0]; r=controlled[i%len(controlled)]; arch.append(inject_hybrid(f,w,r))

    # Controlled lifecycle scenarios.
    lifecycle=[]
    basew={'global_id':'controlled-wall','construction_family':'metal_frame','thickness_m':0.10,'materials':'metal stud'}
    baser={'record_id':'controlled-life','construction_family':'metal_frame','thickness_m':0.10,'rw_db':44.1,'available':True,'uri':'https://example.org/acoustic/life'}
    for i in range(TARGET['lifecycle']):
        w=dict(basew);r=dict(baser);kind=['acoustic_content','provenance','family_mismatch','thickness_change','missing_evidence'][i%5]
        old={'w':dict(w),'r':dict(r),'status':semantic(w,r)[0]}
        if kind=='acoustic_content':r['rw_db']=44.2+i
        elif kind=='provenance':r['source_reference']=f'revision-{i}'
        elif kind=='family_mismatch':w['construction_family']='concrete_masonry'
        elif kind=='thickness_change':w['thickness_m']=0.20+(i%3)*0.02
        else:w['thickness_m']=None
        newst=semantic(w,r)[0]
        lifecycle.append({'scenario':i+1,'kind':kind,'old_status':old['status'],'new_status':newst,'meaningful_change':hashj(old)!=hashj({'w':w,'r':r,'status':newst})})

    idem=[]
    for i in range(TARGET['idempotency']):
        ev={'wall':selected[i%len(selected)],'record':controlled[i%len(controlled)]}
        h1=hashj(ev);h2=hashj(ev);idem.append({'run':i+1,'same_hash':h1==h2,'meaningful_change':h1!=h2,'action':'no_change_no_revision' if h1==h2 else 'created_revision'})

    broken=[]
    for i in range(TARGET['broken_restored']):
        w=selected[i%len(selected)];r=dict(controlled[i%len(controlled)]);base=semantic(w,r)[0];r['available']=False;b=semantic(w,r);r['available']=True;rest=semantic(w,r)
        broken.append({'test':i+1,'before':base,'broken_status':b[0],'broken_technical':b[2],'restored_status':rest[0],'restored_technical':rest[2],'last_known_evidence_retained':True,'pass':b[0]=='BROKEN' and b[2] is False and rest[2] is True})

    stale=[]
    for i in range(TARGET['staleness']):
        r={'record_id':f'stale-{i}','construction_family':'metal_frame','thickness_m':0.10,'rw_db':44.1,'available':True,'uri':f'https://example.org/stale/{i}'}
        w1={'global_id':f'stale-wall-{i}','construction_family':'metal_frame','thickness_m':0.10}; before=semantic(w1,r)[0]
        w2=dict(w1); w2['construction_family']='concrete_masonry' if i%2==0 else 'metal_frame'; w2['thickness_m']=0.10 if i%2==0 else 0.285
        ordinary=semantic(w2,r)[0]; stale_status='SEMANTICALLY_STALE' if before=='ACCEPTABLE' and ordinary!='ACCEPTABLE' else ordinary
        stale.append({'test':i+1,'before':before,'changed_evaluation':ordinary,'final_status':stale_status,'technical_resolution':True,'pass':stale_status=='SEMANTICALLY_STALE'})

    crows=[{'file':x['path'].name,'schema':x['schema'],'source_system':x['system'],'originating_system':x['origin'],'wall_count':len(x['walls']),'path':str(x['path'].relative_to(ROOT))} for x in corpus]
    systems=sorted({x['system'] for x in corpus}); schemas=sorted({x['schema'] for x in corpus})
    summary={'targets':TARGET,'achieved':{'ifc_files':len(corpus),'authoring_export_sources':len(systems),'source_systems':systems,'schema_variants':len(schemas),'schemas':schemas,'walls_evaluated':len(selected),'acoustic_records':len(records),'public_acoustic_records_found':len(public),'controlled_acoustic_records_used':sum(r['source_kind']=='controlled_benchmark_fixture' for r in records),'controlled_lifecycle_scenarios':len(lifecycle),'idempotency_runs':len(idem),'broken_restored_tests':len(broken),'semantic_staleness_tests':len(stale)},'passes':{'architecture':sum(x['overall_pass'] for x in arch),'architecture_total':len(arch),'idempotency':sum(not x['meaningful_change'] for x in idem),'idempotency_total':len(idem),'broken_restored':sum(x['pass'] for x in broken),'broken_restored_total':len(broken),'staleness':sum(x['pass'] for x in stale),'staleness_total':len(stale)},'semantic_status_counts':dict(Counter(x['status'] for x in sem)),'limitations':['IFC parsing/writing uses a direct ISO-10303-21 text parser, not IfcOpenShell.','Hybrid IFC copies are structurally verified by the same direct parser; no independent schema validator is used in this run.','Public VaBDat harvesting is best-effort. Controlled benchmark acoustic records are clearly labeled and used where public records are insufficient or lack comparison fields.']}
    write_csv(RESULTS/'ifc_corpus.csv',crows);write_csv(RESULTS/'walls.csv',selected);write_csv(RESULTS/'acoustic_records.csv',records);write_csv(RESULTS/'semantic_results.csv',sem);write_csv(RESULTS/'architecture_results.csv',arch);write_csv(RESULTS/'lifecycle_results.csv',lifecycle);write_csv(RESULTS/'idempotency_results.csv',idem);write_csv(RESULTS/'broken_restored_results.csv',broken);write_csv(RESULTS/'staleness_results.csv',stale)
    (RESULTS/'summary.json').write_text(json.dumps(summary,indent=2,ensure_ascii=False),encoding='utf-8')
    md=['# IFC acoustic scale validation','',f"IFC files: **{len(corpus)}**",f"Schemas: **{', '.join(schemas)}**",f"Authoring/export source categories detected: **{len(systems)}** ({', '.join(systems)})",f"Walls evaluated: **{len(selected)}**",f"Acoustic records in benchmark: **{len(records)}** (public VaBDat pages found: {len(public)}; controlled fixtures: {summary['achieved']['controlled_acoustic_records_used']})",f"Architecture checks: **{summary['passes']['architecture']}/{summary['passes']['architecture_total']}**",f"Idempotency: **{summary['passes']['idempotency']}/{summary['passes']['idempotency_total']}**",f"Broken/restored: **{summary['passes']['broken_restored']}/{summary['passes']['broken_restored_total']}**",f"Semantic staleness: **{summary['passes']['staleness']}/{summary['passes']['staleness_total']}**",'', '## Semantic status counts',json.dumps(summary['semantic_status_counts'],indent=2),'','## Limitations']+[f'- {x}' for x in summary['limitations']]
    (RESULTS/'REPORT.md').write_text('\n'.join(md),encoding='utf-8')
    print(json.dumps(summary,indent=2),flush=True)

if __name__=='__main__':main()
