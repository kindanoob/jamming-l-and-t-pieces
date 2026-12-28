import z3,numpy as np
from tree import Gen
from fractions import Fraction
class Gen2(Gen):
    """clause pool in numpy; picks the clause with the fewest feasible alternatives."""
    def prep(s):
        rows=[];alt=[];s.off=[];  # flat alternatives
        for c in s.cl:
            s.off.append(len(alt))
            for al in c:
                alt.append((len(rows),len(rows)+len(al)));rows+=al
        s.off.append(len(alt));s.R=np.array(rows,float);s.start=np.array([p for p,_ in alt]);s.off=np.array(s.off);s.n=len(s.cl)
    def models(s,V): # V: m x (nv+1) -> m x alts bool
        ok=(V@s.R.T>=-1e-7).astype(np.int8);return np.minimum.reduceat(ok,s.start,axis=1).astype(bool)
    def run(s):
        s.prep();return s.go([],np.zeros(len(s.start),bool),np.zeros((0,s.nv+1)))
    def val(s):
        m=s.sol.model();return np.array([1.0]+[float(Fraction(str(m.eval(v,model_completion=True).as_fraction()))) for v in s.v])
    def go(s,C,dead,V,usedc=frozenset()):
        s.nodes+=1
        if len(V)==0:
            if s.sol.check()==z3.unsat:s.leaves+=1;return('L',s.farkas(C))
            V=s.val()[None]
        S=s.models(V);dead=dead.copy();known=S.any(0)&~dead
        # clauses satisfied by every known model carry no information; still allowed
        sizes=np.diff(s.off)
        def lbs():return np.add.reduceat(known.astype(int),s.off[:-1])
        satc=np.logical_or.reduceat(S,s.off[:-1],axis=1)   # models x clauses
        done=satc.all(0);best=None
        for u in usedc:done[u]=True
        if done.all():
            for v in V:
                fr=[k for k in range(1,s.nv+1) if abs(v[k]-round(v[k]))>1e-6]
                if fr:break
            assert fr,('integer jam',V)
            k=fr[0];fl=int(np.floor(v[k]));e=[0]*s.nv;e[k-1]=1
            ch=[]
            for al in ([tuple([fl]+[-c for c in e])],[tuple([-fl-1]+e)]):
                s.sol.push();s.sol.add([s.ex(f) for f in al]);x=np.array(al[0],float)
                ch.append(s.go(C+al,dead,V[V@x>=-1e-9],usedc));s.sol.pop()
            return('C',k-1,fl,ch)
        while True:
            L=lbs().astype(float)*1000+sizes;L[done]=1e18;i=int(L.argmin())
            if best is not None and L[i]>=best[0] or done.all():break
            lim=best[0] if best else 1e18
            for j in range(s.off[i],s.off[i+1]):
                if known[j] or dead[j]:continue
                al=s.cl[i][j-s.off[i]];s.sol.push();s.sol.add([s.ex(f) for f in al])
                if s.sol.check()==z3.sat:
                    v=s.val();V=np.vstack([V,v]);known|=s.models(v[None])[0]&~dead;known[j]=True
                    s.sol.pop()
                    if known[s.off[i]:s.off[i+1]].sum()*1000>=lim:break
                else:dead[j]=True;s.sol.pop()
            else:
                done[i]=True;c=known[s.off[i]:s.off[i+1]].sum()*1000+sizes[i]
                if best is None or c<best[0]:best=(c,i)
                if c<1000:break
                continue
            done[i]=True
        i=best[1];S=s.models(V);ch=[]
        for j in range(s.off[i],s.off[i+1]):
            al=s.cl[i][j-s.off[i]];s.sol.push();s.sol.add([s.ex(f) for f in al])
            ch.append(s.go(C+list(al),dead,V[S[:,j]] if not dead[j] else np.zeros((0,s.nv+1)),usedc|{i}));s.sol.pop()
        return('S',i,ch)
