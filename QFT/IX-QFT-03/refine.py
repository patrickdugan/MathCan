from reference import *
if __name__=='__main__':
 n=int(sys.argv[1]);d=int(sys.argv[2]);l=float(sys.argv[3]);J=float(sys.argv[4]);f=R/f'quantum_{n}.json';rows=json.loads(f.read_text());q=quantum(n,d,l,J);rows=[r for r in rows if (r['d'],r['l'],r['J'])!=(d,l,J)]+q;f.write_text(json.dumps(rows));print(n,d,l,J,[(r['t'],r['prop_s'],r['top2']) for r in q],flush=True);print('RSS KiB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
