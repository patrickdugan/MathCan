"""Exact rational arithmetic for conditional continuous-time omitted-insertion bound."""
from fractions import Fraction as F
from math import ceil
import json
from pathlib import Path

def exp_upper(x):
    assert x>=0
    k=max(1,ceil(x)); z=x/k
    term=F(1); s=term
    for n in range(1,21): term*=z/n; s+=term
    s+=term*z/21/(1-z/22)
    den=10**14; s=F(ceil(s*den),den)
    return s**k

def bound(l,J,t,B,P,R,rho,a):
    assert l>=0 and 0<=J<F(1,2) and t>=0 and B>0 and P>0 and R>=0 and rho>1 and a>0
    gamma=max(abs(a*a-1),abs(a*a-1-3*l*B*B))/(2*a)
    g=gamma+J/a*(rho+1/rho)
    E=exp_upper(g*t)
    b2=6*l*B/(a*a); b23=18*l*B/(a*a); b3=6*l/(a**3)
    U=E; V=b2*t*E**2; W=(b23*b2*t*t/2+b3*t)*E**3
    v=[W/(2*a), W/2, (2*B*W/a+6*U*V/a**2)/4, (2*P*W+6*U*V)/4,
       (3*P*P*W+18*P*U*V+6*U**3)/8, W/a+3*U*V/a**2+U**3/a**3,W/a+3*U*V/a**2+U**3/a**3]
    return [q*l*t*B/4*2/(rho-1)*rho**(-R) for q in v]

def best(l,J,t,B,P,R):
    candidates=[(bound(l,J,t,B,P,R,r,a),r,a) for r in map(F,['1.25','1.5','2','3','4','6','8','12']) for a in map(F,['1','1.25','1.5','2','3','4'])]
    return min(candidates,key=lambda x:max(x[0]))

def energy_caps_ok(l,J,E,B,P):
    return E<=P*P/2 and E<=(1-2*J)*B*B/2+l*B**4/4

def main():
    rows=[]
    for l,J,E,B,P in [(F('.05'),F('.15'),F(4),F(3),F(3)),(F('.2'),F('.4'),F(4),F(3),F(3)),(F('.05'),F('.15'),F(64),F(8),F(12)),(F('.2'),F('.4'),F(64),F(6),F(12))]:
      assert energy_caps_ok(l,J,E,B,P)
      for t in map(F,['1','2','4','8']):
        for R in [2,4,6,8,12,16,24,32]:
          v,r,a=best(l,J,t,B,P,R)
          def up(x):
              if not x:return '0'
              k=len(str(x.numerator))-len(str(x.denominator)); scale=F(10)**(k-8)
              return str(ceil(x/scale)*scale)
          rows.append(dict(l=str(l),J=str(J),E=str(E),B=str(B),P=str(P),t=str(t),R=R,rho=str(r),a=str(a),bounds=[up(q) for q in v],max_bound=float(max(v)),pass_1e3=max(v)<=F(1,1000)))
    p=Path(__file__).parent/'receipts'/'certificate.json';p.write_text(json.dumps(rows,indent=2))
    for l,J,E in sorted({(r['l'],r['J'],r['E']) for r in rows}):
        print(l,J,E,[(t,next((r['R'] for r in rows if r['l']==l and r['J']==J and r['E']==E and r['t']==t and r['pass_1e3']),None)) for t in ['1','2','4','8']],flush=True)
if __name__=='__main__':main()
