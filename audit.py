"""Check the source and strict compiler logs for the archived or regenerated DAG."""
import json,re,hashlib,pathlib,argparse
from collections import Counter
root=pathlib.Path(__file__).resolve().parent
ap=argparse.ArgumentParser()
ap.add_argument('--logs',default='recheck',help='directory of logs next to this file')
ap.add_argument('--index',action='store_true',help='write the axiom index')
args=ap.parse_args()
data=json.loads((root/'order.json').read_text(encoding='utf-8-sig'))
def require(x,tag):
    if not x:raise ValueError(tag)
seen=set()
expected={'propext','Quot.sound','Classical.choice'}
known={}
rows=['Module\tDeclaration\tAxioms']
errors=[]
for m,x in data.items():
    require(re.fullmatch(r'[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*',m),m)
    rel=m.replace('.','/')+'.lean'
    require(rel==x['file'],m)
    src=root/'source'/rel
    log=root/args.logs/(m+'.log')
    require(src.is_file() and not src.is_symlink(),m)
    s=src.read_text(encoding='utf-8-sig')
    raw=src.read_bytes()
    require(x['sha256']==hashlib.sha256(raw).hexdigest(),m+' source digest')
    ll=log.read_text(encoding='utf-8-sig')
    require('module='+m+'\n' in ll and 'sha256='+x['sha256']+'\n' in ll,m+' log digest')
    require('Lean (version 4.36.0,' in ll and '\nexit=0\n' in ll,m+' nonzero exit')
    require(all(f in ll for f in ('-DwarningAsError=true','-DautoImplicit=false','-DrelaxedAutoImplicit=false')),m+' flags')
    require(not re.search(r'\bsorryAx\b|\berror:|\bwarning:',ll),m+' evidence')
    deps=re.findall(r'^(?:(?:public|meta) )*import\s+(\S+)',s,re.M)
    require([d for d in deps if d in data]==x['deps'] and set(x['deps'])<=seen,m+' local imports')
    require(all(d in seen or d.split('.')[0] in {'Mathlib','Lean','Std','Batteries','Qq','Aesop'} for d in deps),m+' foreign import')
    for d in deps:
        if d not in data:known[d]=True
    seen.add(m)
    # A diagnostic only. The Lean kernel and #print axioms supply the proof checks.
    code=re.sub(r'--[^\n]*|/-.*?-/',' ',s,flags=re.S)
    require(not re.search(r'\b(?:sorry|admit|sorryAx|native_decide|axiom|unsafe)\b',code),m+' code audit')
    parsed=re.findall(r"'([^\n]+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",ll)
    require(len(parsed)>=len(re.findall(r'^\s*#print axioms\b',code,re.M)),m+' missing axiom report')
    for name,axs in parsed:
        axioms={q.strip() for q in axs.split(',') if q.strip()}
        require(axioms<=expected,m+' unexpected axiom at '+name)
        rows.append(m+'\t'+name+'\t'+', '.join(sorted(axioms)))
require(any('\tBarycenter.P2.certified\t' in r for r in rows),'missing main theorem')
require((root/'source/antsrc/LICENSE').is_file(),'missing third-party license')
if args.index:(root/'axioms.tsv').write_text('\n'.join(rows)+'\n',encoding='utf8',newline='\n')
print('Verified',len(seen),'modules,',len(known),'distinct external imports,',len(rows)-1,'axiom reports.')
print('Local dependencies and source hashes match. All recorded exits are zero.')
print('Axiom reports use only propext, Classical.choice, Quot.sound or a subset.')

