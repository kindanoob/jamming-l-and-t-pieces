"""Refutation trees with Farkas leaves. A form is a tuple (c0, c1..cn) meaning c0+sum ci*vi >= 0.
A clause is a list of alternatives, each a list of forms."""
import z3
from fractions import Fraction
from math import gcd
class Gen:
    def __init__(s,clauses,nv):
        s.cl=clauses;s.nv=nv;s.v=[z3.Real(f'v{i}') for i in range(nv)];s.nodes=0;s.memo={};s.leaves=0
        s.sol=z3.SolverFor('QF_LRA')
    def ex(s,f):
        e=s.memo.get(f)
        if e is None:e=s.memo[f]=s._ex(f)
        return e
    def _ex(s,f): return f[0]+z3.Sum([c*v for c,v in zip(f[1:],s.v) if c]+[z3.RealVal(0)])>=0
    def farkas(s,C):
        # small core first, then multipliers
        q=z3.SolverFor('QF_LRA');ps=[z3.Bool(f'p{i}') for i in range(len(C))]
        for p,f in zip(ps,C):q.add(z3.Implies(p,s.ex(f)))
        assert q.check(*ps)==z3.unsat
        core=sorted(int(str(p)[1:]) for p in q.unsat_core())
        ch=len(core)>3
        while ch:
            ch=False
            for i in core:
                r=[j for j in core if j!=i]
                if q.check(*[ps[j] for j in r])==z3.unsat: core=sorted(int(str(p)[1:]) for p in q.unsat_core());ch=True;break
        l=[z3.Real(f'l{i}') for i in core];q=z3.Solver();q.add([x>=0 for x in l])
        for t in range(1,s.nv+1):q.add(z3.Sum([C[i][t]*x for i,x in zip(core,l)])==0)
        q.add(z3.Sum([C[i][0]*x for i,x in zip(core,l)])==-1);assert q.check()==z3.sat
        m=q.model();L=[Fraction(m.eval(x,model_completion=True).as_fraction()) for x in l]
        d=1
        for x in L:d=d*x.denominator//gcd(d,x.denominator)
        return [(int(x*d),i) for x,i in zip(L,core) if x]
def used(t,S):
    if t[0]=='S':
        S.add(t[1])
        for c in t[2]:used(c,S)
    elif t[0]=='C':
        for c in t[3]:used(c,S)
