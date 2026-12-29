"""Verify all recorded distribution bytes. This does not check mathematical truth."""
from pathlib import Path
import sys,hashlib,re
base=Path(__file__).resolve().parent
manifest=base/'SHA256SUMS'
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
if len(sys.argv)>1 and sha(manifest)!=sys.argv[1].lower():
    raise SystemExit('Unexpected manifest SHA256')
seen=set()
for row in manifest.read_text(encoding='utf8').splitlines():
    val,sep,s=row.partition('  ')
    f=base/s
    if (not sep or not re.fullmatch('[0-9a-f]{64}',val) or not s or s in seen or
        f.is_symlink() or not f.is_file() or not f.resolve().is_relative_to(base)
        or f.resolve().relative_to(base).as_posix()!=s or sha(f)!=val):
        raise SystemExit('Invalid file or record: '+s)
    seen.add(s)
print('Verified',len(seen),'files. Manifest SHA256',sha(manifest))
