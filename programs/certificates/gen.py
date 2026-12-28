"""Finds the trees behind the lower bounds. Usage: python gen.py L   or   python gen.py T   (needs z3-solver and numpy; the trees may come out slightly different each time)
Writes one file c_<piece><number>_<orientations>.pkl per case. About 10 minutes on 4 cores for each."""
import sys,itertools,time,pickle
import z3
from tree import *
from tree2 import Gen2
# variables: a b x0 y0 x1 y1 x2 y2
NV=8
def lin(c0=0,**k):
    n=['a','b','x0','y0','x1','y1','x2','y2'];return tuple([c0]+[k.get(t,0) for t in n])
add=lambda f,g:tuple(p+q for p,q in zip(f,g)); neg=lambda f:tuple(-p for p in f); sub=lambda f,g:add(f,neg(g))
K=lambda c:lin(c); A=lin(a=1);B=lin(b=1);Z=lin()
def mul(c,f):return tuple(c*p for p in f)
def geom(g,r):
    if g=='T': S=[(Z,mul(2,A),Z,Z),(A,A,Z,B)];w=mul(2,A);h=B
    else: S=[(Z,A,Z,Z),(Z,Z,Z,B)];w=A;h=B
    if r>=4:S=[(sub(w,X),sub(w,x),y,Y) for x,X,y,Y in S]
    for _ in range(r%4):S=[(sub(h,Y),sub(h,y),x,X) for x,X,y,Y in S];w,h=h,w
    return S,w,h
ge=sub; gt=lambda f,g:sub(sub(f,g),K(1))
def N(g):return add(B,mul(2 if g=='T' else 1,A))
def piece(i):return lin(**{f'x{i}':1}),lin(**{f'y{i}':1})
def region(g,k):
    c=[[[gt(A,Z)]]]
    if g=='T':
        c.append([[gt(B,Z)]])
        a2,a3,a4,a6=mul(2,A),mul(3,A),mul(4,A),mul(6,A);b2,b3=mul(2,B),mul(3,B)
        if k==2: c+=[[[gt(a2,add(b3,K(1)))],[gt(B,add(a2,K(1)))]],[[ge(a3,B)],[gt(B,add(a4,K(1)))]]]
        if k==3: c+=[[[gt(A,add(b2,K(1)))],[gt(B,add(a6,K(2)))]]]
    else:
        c.append([[ge(B,A)]])
        if k>=2:
            c.append([[gt(B,add(A,K(1)))]] if k==2 else [[gt(B,add(mul(2,A),K(2)))]])
            if g=='L':
                e=3 if k==2 else 5; c.append([[ge(A,K(2))],[ge(K(e-1),B)],[ge(B,K(e+1))]])
    return c
def boards(g,ors):
    c=[];n=N(g);segs=[]
    for i,r in enumerate(ors):
        S,w,h=geom(g,r);x,y=piece(i)
        c.append([[ge(x,Z),ge(y,Z),ge(n,add(x,w)),ge(n,add(y,h))]])
        segs.append([(add(x,p),add(x,q),add(y,u),add(y,v)) for p,q,u,v in S])
    for j in range(len(ors)):
        for i in range(j):
            for p,q,u,v in segs[i]:
                for P,Q,U,V in segs[j]:c.append([[gt(P,q)],[gt(p,Q)],[gt(U,v)],[gt(u,V)]])
    return c,[t for T in segs for t in T]
def point(g,occ,pt):
    r,X,Y=pt;S,w,h=geom(g,r);n=N(g)
    c=[[gt(Z,X)],[gt(add(X,w),n)],[gt(Z,Y)],[gt(add(Y,h),n)]]
    for x1,x2,y1,y2 in occ:
        for p,q,u,v in S:c.append([ge(add(X,q),x1),ge(x2,add(X,p)),ge(add(Y,v),y1),ge(y2,add(Y,u))])
    return c
def allpoints(g,occ):
    P=[]
    for r in range(8 if g=='M' else 4):
        S,w,h=geom(g,r)
        xs=dict.fromkeys([Z]+[add(sub(o[1],p),K(1)) for o in occ for p,_,_,_ in S]);ys=dict.fromkeys([Z]+[add(sub(o[3],u),K(1)) for o in occ for _,_,u,_ in S])
        P+=[(r,X,Y) for X in xs for Y in ys]
    return P
def job(t):
    g,k,ors=t;t0=time.time();base,occ=boards(g,ors);cl=region(g,k)+base;P=allpoints(g,occ)
    G=Gen2(cl+[point(g,occ,p) for p in P],NV);tr=G.run();S=set();used(tr,S)
    return t,[P[i-len(cl)] for i in sorted(S) if i>=len(cl)],len(cl),tr,G.nodes,time.time()-t0,P
if __name__=='__main__':
    from concurrent.futures import ProcessPoolExecutor
    J=[(g,k,o) for g in sys.argv[1] for k in (1,2,3) for o in itertools.combinations_with_replacement(range(4),k)]
    with ProcessPoolExecutor(4) as ex:
        R=[]
        for r in ex.map(job,sorted(J,key=lambda t:t[1]),chunksize=1):
            R.append(r);pickle.dump(r,open('c_%s%d_%s.pkl'%(r[0][0],r[0][1],''.join(map(str,r[0][2]))),'wb'));print(r[0],"points",len(r[1]),"nodes",r[4],round(r[5],1),flush=True)
    print('total',sum(r[4] for r in R));
