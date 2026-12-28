"""Unequal arms: find the trees which show that fewer copies are not enough.
Forms over 1,p,q,b,x0,y0,x1,y1,x2,y2. Needs z3-solver and numpy. Run for each of
0 00 01 02 000 001 002 003 012, for example: python trees.py 012   (up to 16 minutes)"""
import sys,pickle,time
from forms import jam,cover,fits,miss,barsAt,wh,fadd,fm,trim,stream
from tree2 import Gen2
from tree import used
P,Q,B=[0,1],[0,0,1],[0,0,0,1]
AT=[([0]*(4+2*i)+[1],[0]*(5+2*i)+[1]) for i in range(3)]
def L(c,p=0,q=0,b=0):return [c,p,q,b]
def f(s):
    g=lambda p,q,b:eval(s,dict(p=p,q=q,b=b));c=g(0,0,0);return trim([c,g(1,0,0)-c,g(0,1,0)-c,g(0,0,1)-c])
# every range is a list of "expression >= 0"
G2=[['b-q','2*q+1-p-b','3*p+1-b'],['p+1-q','b+1-q','2*p+1-b'],['2*b+1-p-q','2*p+1-b','q+3-b'],['b-q','q-b','4*p+1-b'],
 ['b+1-p-q','2*q+2-p-2*b'],['b-p-q-1','p+q+1-b'],['p-b','3*b+1-p-q'],['b-2*p-q-1','3*p+q+1-b'],['1-q','2*p+q+2-b']]
G3=[['2*b+2-p-q','2*q+4*p+2-b'],['p-b','4*b+2-p-q'],['2*p-b','3*b+2-p-q'],['b-2*p-1','2*p+1-b','5*p+4-q'],['p-1','1-p','3*q+4-b','b-q'],
 ['-p','1-q','b-5','5-b'],['-p','q-5','5-q','1-b']]
dom=[[[f('p')]],[[f('q-p')]],[[f('q-1')]],[[f('b-1')]]]
neg=lambda R:[[f('-1-('+e+')')] for e in R]
def region(k):return dom+([neg(R) for R in G2] if k>=2 else [])+([neg(R) for R in G3] if k>=3 else [])
def order(ors):return [[[ [0]*(4+2*i)+[-1,0,1] ]] for i in range(len(ors)-1) if ors[i]==ors[i+1]]
def points(ors):
    occ=[c for i,r in enumerate(ors) for c in barsAt(P,Q,B,(r,)+AT[i])];out=[]
    for r in range(4):
        S=barsAt(P,Q,B,(r,[],[]))
        t=lambda f:tuple(trim(f))
        xs=dict.fromkeys([()]+[t(fadd(fadd(o[1],fm(s[0])),[1])) for o in occ for s in S]);ys=dict.fromkeys([()]+[t(fadd(fadd(o[3],fm(s[2])),[1])) for o in occ for s in S])
        out+=[(r,list(X),list(Y)) for X in xs for Y in ys]
    return out
def clauses(ors,pts,extra=[]):
    k=len(ors);return jam(P,Q,B,region(k)+order(ors)+extra,[(r,)+AT[i] for i,r in enumerate(ors)],pts)
if __name__=='__main__':
    ors=tuple(map(int,sys.argv[1]));t0=time.time();pts=points(ors);cl=clauses(ors,pts);n=1+3+2*len(ors)
    pad=lambda f:tuple(list(f)+[0]*(n-len(f)))
    G=Gen2([[[pad(f) for f in al] for al in c] for c in cl],n-1);tr=G.run();S=set();used(tr,S)
    pickle.dump((ors,pts,len(cl)-len(pts),tr),open('c_'+sys.argv[1]+'.pkl','wb'));print(ors,'points',len([i for i in S if i>=len(cl)-len(pts)]),'nodes',G.nodes,f'{time.time()-t0:.0f}s',flush=True)
