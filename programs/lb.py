"""Lower bounds for ALL a,b. k pieces jam the board => every origin of every orientation is out of
domain or inside one of the forbidden rectangles. We add such necessary conditions one at a time at
points with linear coordinates; 'unsat' therefore proves there is no jam with k pieces.
usage: lb.py g k o2,o3"""
import sys,time,itertools
from z3 import *
def geom(g,a,b,r):
    # list of (x1,x2,y1,y2) inclusive, width-1, height-1
    if g=='T': S=[(0,2*a,0,0),(a,a,0,b)];w=2*a;h=b
    else: S=[(0,a,0,0),(0,0,0,b)];w=a;h=b
    if r>=4: S=[(w-X,w-x,y,Y) for x,X,y,Y in S]
    for _ in range(r%4):
        S=[(h-Y,h-y,x,X) for x,X,y,Y in S]; w,h=h,w
    return S,w,h
def region(g,k,a,b):
    if g=='T':
        D=Or(And(2*a<=3*b+1,b<=2*a+1),And(3*a+1<=b,b<=4*a+1)); F=Or(a>2*b+1,b>6*a+2)
        return And(a>=1,b>=1,{1:True,2:Not(D),3:F}[k])
    e=lambda q:And(a==1,b==q) if g=='L' else BoolVal(False)
    return And(a>=1,b>=a,{1:BoolVal(True),2:And(b>a+1,Not(e(3))),3:And(b>2*a+2,Not(e(5)))}[k])
def prove(g,k,ors,tmax=3000):
    a,b=Ints('a b'); N=a+b+(a if g=='T' else 0)   # last index of the board
    P=[(Int(f'x{i}'),Int(f'y{i}')) for i in range(k)]
    s=SolverFor('QF_LIA'); s.add(region(g,k,a,b)); segs=[]
    for i,r in enumerate(ors):
        S,w,h=geom(g,a,b,r);x,y=P[i]
        s.add(x>=0,y>=0,x+w<=N,y+h<=N)
        T=[(x+p,x+q,y+u,y+v) for p,q,u,v in S]
        for U in segs:
            for p,q,u,v in T:
                for P_,Q,U_,V in U: s.add(Or(q<P_,Q<p,v<U_,V<u))
        segs.append(T)
    occ=[t for T in segs for t in T]; O=range(8 if g=='M' else 4); info=[]
    for r in O:
        S,w,h=geom(g,a,b,r)
        R=[(X1-q,X2-p,Y1-v,Y2-u) for p,q,u,v in S for X1,X2,Y1,Y2 in occ]
        info.append((N-w,N-h,R))
    zero=IntVal(0);n=0;t0=time.time()
    while True:
        c=s.check()
        if c==unsat: return 'unsat',n,round(time.time()-t0,1)
        if c!=sat or time.time()-t0>tmax: return 'UNKNOWN',n,round(time.time()-t0,1)
        m=s.model(); ev=lambda e:m.eval(e+zero,model_completion=True).as_long(); found=False
        for W,H,R in info:
            WW,HH=ev(W),ev(H); Q=[tuple(ev(z) for z in q) for q in R]
            xs=[(0,zero)]+[(q[1]+1,R[i][1]+1) for i,q in enumerate(Q)]
            ys=[(0,zero)]+[(q[3]+1,R[i][3]+1) for i,q in enumerate(Q)]
            hit=[(X+Y,i,j) for i,(X,_) in enumerate(xs) for j,(Y,_) in enumerate(ys)
                 if 0<=X<=WW and 0<=Y<=HH and not any(q[0]<=X<=q[1] and q[2]<=Y<=q[3] for q in Q)]
            if hit:
                hit.sort(); found=True
                for _,i,j in hit[:1]:
                    X,Y=xs[i][1],ys[j][1];n+=1
                    s.add(Or(X<0,X>W,Y<0,Y>H,*[And(q[0]<=X,X<=q[1],q[2]<=Y,Y<=q[3]) for q in R]))
        if not found: return 'JAM a=%d b=%d %s'%(ev(a),ev(b),[(ev(x),ev(y),r) for (x,y),r in zip(P,ors)]),n,round(time.time()-t0,1)
if __name__=='__main__':
    g,k=sys.argv[1],int(sys.argv[2]); ors=(0,)+tuple(int(c) for c in sys.argv[3].split(',') if c)
    print(g,k,ors,*prove(g,k,ors),flush=True)
