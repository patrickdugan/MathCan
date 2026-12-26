"""Replay pinned source audit against locally checked-out upstream repos."""
import argparse, hashlib, json, subprocess
from pathlib import Path

def check(root):
    manifest=json.loads(Path(__file__).with_name('proof_pins.json').read_text())
    rows=[]
    for entry in manifest:
        local=Path(root)/entry['repo'].replace('/','--')
        head=subprocess.check_output(['git','-C',str(local),'rev-parse','HEAD'],text=True).strip()
        if head!=entry['commit']: raise AssertionError('wrong commit: '+entry['repo'])
        raw=(local/entry['path']).read_bytes()
        blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
        if blob!=entry['blob']:raise AssertionError('wrong blob: '+entry['path'])
        content=raw.decode()
        for anchor in entry['anchors']:
            if anchor not in content:raise AssertionError('missing anchor: '+anchor)
        rows.append({'repo':entry['repo'],'commit':head,'path':entry['path'],'blob':blob,'anchors_checked':len(entry['anchors'])})
    return {'rows':rows,'scope':'source pin and anchors only; not a proof of security or deployed configuration'}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--root',required=True)
    print(json.dumps(check(p.parse_args().root),indent=2))
