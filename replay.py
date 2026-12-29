"""Use lake env python replay.py inside the pinned Mathlib project. Fresh build by default."""
import os,sys,re,pathlib,subprocess,time,json,hashlib,argparse
p=pathlib.Path(__file__).resolve().parent
ap=argparse.ArgumentParser()
ap.add_argument('--resume',action='store_true',help='reuse only matching outputs from this replay')
ap.add_argument('--gate',type=pathlib.Path,help='optional local slot limiter on the shared Windows host')
ap.add_argument('--threads',default=2,type=int)
a=ap.parse_args()
src=p/'source'
dest=p/'build'
logs=p/'recheck'
for q in [dest,logs]:q.mkdir(exist_ok=True)
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def put(f,x):f.write_text(x,encoding='utf8',newline='\n')
mods=json.loads((p/'order.json').read_text(encoding='utf8'))
lean=subprocess.check_output(['lean','--version'],text=True).strip()
assert '4.36.0' in lean,lean
flags=['-DwarningAsError=true','-DautoImplicit=false','-DrelaxedAutoImplicit=false']
env=os.environ.copy()
env['LEAN_PATH']=str(dest)+os.pathsep+env.get('LEAN_PATH','')
env['LEAN_NUM_THREADS']=str(a.threads)
print(lean,len(mods),'targets',flush=True)
dig={}
for idx,(m,x) in enumerate(mods.items(),1):
    i=src/x['file']
    o=(dest/x['file']).with_suffix('.olean')
    o.parent.mkdir(exist_ok=True,parents=True)
    ph=sha(i)
    assert ph==x['sha256'],m
    identity='\n'.join([lean,*flags,ph]+[dig[u] for u in x['deps']])
    dig[m]=hashlib.sha256(identity.encode()).hexdigest()
    stamp=o.with_suffix('.key')
    log=logs/(m+'.log')
    if (a.resume and log.exists() and stamp.exists() and o.exists() and
         stamp.read_text().strip()==dig[m]+' '+sha(o) and 'exit=0\n' in log.read_text(encoding='utf8')):continue
    t=time.monotonic()
    print(idx,len(mods),m,flush=True)
    command=['lean','-j'+str(a.threads),*flags,'-R',str(src),'-o',str(o),str(i)]
    if a.gate:command=[sys.executable,str(a.gate),*command]
    r=subprocess.run(command,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    out=r.stdout.decode('utf8','replace').replace('\r\n','\n')
    out=out.replace(str(src),'source').replace(str(dest),'build').replace(os.getcwd(),'LEAN_PROJECT')
    put(log,f'{lean}\nmodule={m}\nsha256={ph}\noptions={" ".join(flags)}\nexit={r.returncode}\n'+out)
    if r.returncode or re.search(r'\bsorryAx\b|\bwarning:|\berror:',out):
        print(out[:3500],flush=True)
        sys.exit(1)
    put(stamp,dig[m]+' '+sha(o)+'\n')
    print('  ok',round(time.monotonic()-t,2),flush=True)
print('PASS',len(mods),'modules',flush=True)

