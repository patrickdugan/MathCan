from audit import *
if __name__=='__main__':
    d=json.loads((R/'main.json').read_text()); j,sites,mx,mp=params(13);p=np.array(d['cases'][-1]['policy'],dtype=np.int64);rows=[]
    for seed in range(6600,6604):
        x,v,u=draw(13,512,seed);r=dict(seed=seed)
        for dt in [.025,.0125]:
            for k,mode in [('raw',0),('adaptive',4)]:
                b,c,_=estimates(x,v,u,8.,dt,.2,.4,j,sites,mx,mp,mode,p);r[k+str(dt)]=c[:,0].mean(0).tolist()
        rows.append(r)
    (R/'timestep.json').write_text(json.dumps(rows,indent=2))
