"""Small online quantum-target dispatch pilot; empirical refinement, not certification."""
from tebd import *
from audit import analytic
from reference import quantum

def dispatch(n,l,J,t,tol=.01,cap=3.):
    st=time.perf_counter(); stages=[]; value=None; route='abstain'; why='budget_admission'
    if l==0:
        value=analytic(n,t,J);route='analytic_classical';why='quadratic_exact'
    elif n<=4:
        # If a quantum-target answer is requested, use independent quantum evolution;
        # the trajectory controller has no perturbative-remainder certificate.
        for d,dt,chi in [(12,.05,20),(16,.05,24),(16,.025,24),(20,.025,24)]:
            elapsed=time.perf_counter()-st
            if elapsed+max(.02,1.8*stages[-1]['seconds'] if stages else .03)>cap:break
            q=mps(n,d,l,J,t,dt,chi);stages.append(q)
        if len(stages)==4:
            vals=np.array([q['values'] for q in stages]); step=max(abs(vals[2]-vals[1]));cut=max(abs(vals[3]-vals[2]));discard=stages[-1]['discard_vector_bound'];
            # Conservative multiplier on observed numerical changes; no rigorous tail claim.
            if 4*(step+cut)<tol and discard<.001:
                value=vals[-1];route='mps_empirical';why='refinement_pass'
            else:why='refinement_failed'
    elapsed=time.perf_counter()-st
    return dict(n=n,l=l,J=J,t=t,route=route,reason=why,seconds=elapsed,over_budget=elapsed>cap,stages=stages,values=None if value is None else value.tolist())

def main():
    rows=[]
    for case in [(16,0.,.4,4.),(2,.035,.15,2.),(2,.2,.4,2.),(4,.05,.15,4.),(8,.05,.15,4.)]:
        q=dispatch(*case)
        if q['n']==2 and q['values'] is not None:
            ref=quantum(2,40,q['l'],q['J'])[0];q['audit_error']=float(max(abs(np.array(q['values'])-ref['values'])))
        rows.append(q);print(case,q['route'],round(q['seconds'],3),q.get('audit_error'),flush=True)
    (R/'dispatch.json').write_text(json.dumps(rows,indent=2))
if __name__=='__main__':main()
