"""Upper bounds for ALL a,b: each explicit layout fits, is disjoint and blocks every origin (z3, own geometry)."""
from z3 import *
from lb import geom
a,b,X,Y=Ints('a b X Y')
def L(ex):
    B=[(a==b,2,[(a-1,0,0),(a,a,0)]),(b==a+1,2,[(0,a,0),(b,a,0)])]
    if ex:B+=[(And(a==1,b==3),2,[(1,0,0),(2,1,2)]),(And(a==1,b==5),3,[(0,0,0),(1,2,1),(1,4,3)])]
    B+=[(And(b>=a+2,b<=2*a+1),3,[(b-a-2,0,0),(b-a-1,a,0),(b,a,0)]),
     (b==2*a+2,3,[(a-1,0,0),(a,b,3),(a,a+1,1)] if ex else [(a-1,0,0),(a,b,7),(a,1,3)]),
     (b>=2*a+3,4,[(a-1,a,0),(0,a-1,1),(b-a+1,0,2),(a,b-a+1,3)])]
    return And(a>=1,b>=a),B
def T():
    D=Or(And(2*a<=3*b+1,b<=2*a+1),And(3*a+1<=b,b<=4*a+1)); F=Or(a>2*b+1,b>6*a+2); c=If(a<=b,a,b); d=2*a+1-c; e=2*a-3*b-2
    Z=And(Not(D),Not(F))
    return And(a>=1,b>=1),[(F,4,[(0,c-1,0),(d,0,1),(b,d,2),(c-1,b,3)]),(a==b,2,[(0,a-1,0),(b,2*a,0)]),
     (And(D,a>b),2,[(0,b,0),(b,2*a-b,2)]),(And(a<b,b<2*a),2,[(b-a,a-1,0),(a,a,2)]),(And(2*a<=b,b<=2*a+1),2,[(a,a-1,0),(a,b,1)]),
     (And(3*a+1<=b,b<=4*a+1),2,[(a,2*a,0),(b-a,0,2)]),(a==2*b+1,3,[(0,b,0),(0,2*a,0),(b,2*b+1,2)]),
     (And(Z,a>b,a!=2*b+1),3,[(0,e,0),(b,e+b+1,0),(0,e+2*b+2,2)]),(And(Z,a<b,b<=3*a),3,[(0,0,0),(a+1,2*a,0),(2*a+2,0,2)]),
     (And(Z,a<b,b>3*a),3,[(a,2*a,0),(b-a,2*a,0),(b/2,0,2)])]
def q(*c):
    s=Solver();s.add(*c);r=s.check();return str(r) if r!=sat else 'sat '+str(s.model())
for g in 'LMT':
    dom,B=T() if g=='T' else L(g=='L'); N=a+b+(a if g=='T' else 0)
    f=(If(Or(And(2*a<=3*b+1,b<=2*a+1),And(3*a+1<=b,b<=4*a+1)),2,If(Or(a>2*b+1,b>6*a+2),4,3)) if g=='T'
       else 2+If(b>a+1,1,0)+If(b>2*a+2,1,0)-(If(And(a==1,Or(b==3,b==5)),1,0) if g=='L' else 0))
    print(g,'some layout reaches the formula value:',q(dom,Not(Or(*[And(z,f==k) for z,k,_ in B]))))
    for z,k,lay in B:
        occ=[];bad=[]
        for x,y,r in lay:
            S,w,h=geom(g,a,b,r);bad+=[x<0,y<0,x+w>N,y+h>N];t=[(x+p,x+u,y+v,y+W) for p,u,v,W in S]
            bad+=[Not(Or(u<P,U<p,W<V,H<v)) for p,u,v,W in t for P,U,V,H in occ];occ+=t
        for r in range(8 if g=='M' else 4):
            S,w,h=geom(g,a,b,r)
            bad.append(And(X>=0,Y>=0,X+w<=N,Y+h<=N,*[Or(X+u<P,U<X+p,Y+W<V,H<Y+v) for p,u,v,W in S for P,U,V,H in occ]))
        print(g,k,q(dom,z,Or(*bad)),str(z).replace('\n',' ')[:60],flush=True)
