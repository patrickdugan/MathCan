"""Restore and verify IX-QFT-20 archive from repository parts."""
from pathlib import Path
import hashlib,json,zipfile,io
p=Path(__file__).resolve().parent; a=p.parent/'archives'
m=json.loads((a/'IX-QFT-20.parts.json').read_text()); data=[]
for item in m['parts']:
 b=(a/item['name']).read_bytes(); assert len(b)==item['size'] and hashlib.sha256(b).hexdigest()==item['sha256']; data.append(b)
b=b''.join(data); assert len(b)==m['size'] and hashlib.sha256(b).hexdigest()==m['sha256']
(a/m['archive']).write_bytes(b)
with zipfile.ZipFile(io.BytesIO(b)) as z:
 assert z.testzip() is None
 for name in z.namelist():
  q=Path(name); assert not q.is_absolute() and '..' not in q.parts and q.parts[0]==p.name
 z.extractall(p.parent)
print('verified',m['archive'],m['sha256'])
