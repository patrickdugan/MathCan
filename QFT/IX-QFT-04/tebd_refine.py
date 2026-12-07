from tebd import *
rows=[]
for n,l,J,t,d,dt,chi in [(2,.05,.15,2.,16,.0125,24),(2,.05,.15,2.,20,.025,24),(4,.05,.15,4.,20,.025,24),(8,.05,.15,4.,20,.025,24),(16,.05,.15,2.,20,.025,24)]:
 q=mps(n,d,l,J,t,dt,chi);rows.append(q);(R/'tebd_refine.json').write_text(json.dumps(rows,indent=2));print(n,d,dt,q['seconds'],q['maxbond'],q['top2'],flush=True)
