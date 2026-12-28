"""Second solver: rebuild each lower-bound case from lb.py's constraints and give the final list to cvc5."""
import lb,z3,itertools,cvc5
from concurrent.futures import ProcessPoolExecutor
def go(t):
    g,k,o=t; keep=[]
    orig=lb.SolverFor
    def S(x):
        s=orig(x);keep.append(s);return s
    lb.SolverFor=S; r=lb.prove(g,k,(0,)+o); lb.SolverFor=orig
    txt='(set-logic QF_LIA)\n'+keep[0].to_smt2().replace('(set-info :status unknown)','')
    s=cvc5.Solver(cvc5.TermManager());s.setOption('tlimit','50000');p=cvc5.InputParser(s);p.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6,txt,'x');sm=p.getSymbolManager();out=''
    while True:
        c=p.nextCommand()
        if c.isNull():break
        out+=str(c.invoke(s,sm))
    return g,k,o,r[0],out.strip()
if __name__=='__main__':
    J=[(g,k,o) for g in 'LTM' for k in(1,2,3) for o in itertools.combinations_with_replacement(range(8 if g=='M' else 4),k-1)]
    with ProcessPoolExecutor(4) as ex: R=list(ex.map(go,J))
    print(len(R),'cases; z3 unsat',sum(r[3]=='unsat' for r in R),'cvc5 unsat',sum(r[4]=='unsat' for r in R)); print([r for r in R if r[4]!='unsat'][:5])
