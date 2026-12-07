"""Reconstruct original split ZIP and verify/extract missing archived files safely."""
from pathlib import Path
import hashlib,json,zipfile,io,sys
ROOT=Path(__file__).resolve().parent
ARCH=ROOT.parent/'archives'
manifest=json.loads((ARCH/'IX-QFT-19.parts.json').read_text())
assert manifest['archive']=='IX-QFT-19.zip'
def digest(b):return hashlib.sha256(b).hexdigest()
parts=[]
for i,r in enumerate(manifest['parts']):
    assert r['name']==f'IX-QFT-19.zip.part{i:02d}'
    b=(ARCH/r['name']).read_bytes();assert len(b)==r['size'] and digest(b)==r['sha256'],r['name'];parts.append(b)
raw=b''.join(parts);assert len(raw)==manifest['size'] and digest(raw)==manifest['sha256']
# Write to a separate path so an existing unrelated archive cannot be overwritten.
out=ARCH/manifest['archive']
if out.exists():assert out.read_bytes()==raw
else:out.write_bytes(raw)
with zipfile.ZipFile(io.BytesIO(raw)) as z:
    assert z.testzip() is None
    for r in z.infolist():
        if r.is_dir():continue
        path=Path(r.filename);assert path.parts[0]=='IX-QFT-19' and len(path.parts)>1 and '..' not in path.parts and not path.is_absolute()
        dest=ROOT.parent/path;assert dest.resolve().is_relative_to(ROOT.resolve());data=z.read(r)
        if dest.exists():assert dest.read_bytes()==data,f'Existing file differs: {dest}'
        else:dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data)
print(f'Verified original ZIP {digest(raw)}, {len(raw)} bytes; recovered missing files.')
