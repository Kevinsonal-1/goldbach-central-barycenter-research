"""Run a locally compiled check_centers in even blocks. No network or third-party packages."""
from pathlib import Path
import sys, re, subprocess, os
from concurrent.futures import ThreadPoolExecutor
workers=int(sys.argv[1]) if len(sys.argv)>1 else 2
base=Path(__file__).resolve().parent
exe=base/('check_centers.exe' if os.name=='nt' else 'check_centers')
a,b=262144,1048574
def chunk(lo):
    hi=min(b,lo+16382)
    cp=subprocess.run([str(exe),str(lo),str(hi)],capture_output=True,text=True,check=False)
    s=cp.stdout.strip()
    m=re.search(r'checked=(\d+) fallback=(\d+) missing=(\d+)$',s)
    if not m or cp.returncode not in (0,1):
        raise RuntimeError((lo,cp.returncode,s,cp.stderr))
    count,fallback,missing=map(int,m.groups())
    if count!=sum(2*(n//2-(n+3)//4+1) for n in range(lo,hi+1,2)):
        raise RuntimeError(('count mismatch',lo))
    if bool(cp.returncode)!=bool(missing):raise RuntimeError(('status mismatch',lo))
    return s,count,fallback,missing
sums=[0,0,0]
with ThreadPoolExecutor(max_workers=workers) as pool:
    for s,c,f,m in pool.map(chunk,range(a,b+1,16384)):
        print(s,flush=True)
        sums=[x+y for x,y in zip(sums,[c,f,m])]
print('TOTAL checked={} fallback={} missing={}'.format(*sums))
if sums[-1]:sys.exit(1)
