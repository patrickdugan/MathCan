from audit import *
if __name__=='__main__':
    d=json.loads((R/'main.json').read_text());out=[]
    for n,t,seeds,dt,m in [(9,4.,range(6300,6316),.025,1024),(13,8.,range(6400,6416),.025,1024),(13,8.,range(6500,6508),.0125,1024)]:
        p=next(a['policy'] for a in d['cases'] if a['n']==n and a['t']==t and a['l']==.2);out.append(confirm(n,.2,.4,t,p,seeds,m,dt));(R/'confirm.json').write_text(json.dumps(out,indent=2))
