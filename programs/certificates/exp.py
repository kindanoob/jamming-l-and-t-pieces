"""Turns the trees into Lean text. Mirrors the definitions in lean/Jam/Geo.lean and Lower.lean."""
import pickle,sys,glob,os
B=65536
def stream(tr,cl):
    # stack of constraint blocks (sizes) to turn absolute positions into list positions of alt ++ C
    toks=[]
    def walk(t,blocks):
        if t[0]=='L':
            toks.extend([0,len(t[1])])
            for c,i in t[1]:
                pos=0;off=0
                # blocks are oldest first; list is newest first, order kept inside a block
                k=0;st=0
                while i>=st+blocks[k]:st+=blocks[k];k+=1
                p=sum(blocks[k+1:])+(i-st);assert c<B;toks.extend([c,p])
        elif t[0]=='S':
            toks.extend([1,t[1]])
            for al,ch in zip(cl[t[1]],t[2]):walk(ch,blocks+[len(al)])
        else:
            assert 0<=t[2];toks.extend([2,t[1]+1,t[2]])
            for ch in t[3]:walk(ch,blocks+[1])
    walk(tr,[]);return toks
def pack(toks):
    W=[]
    for i in range(0,len(toks),64):
        v=0
        for j,x in enumerate(toks[i:i+64]):v|=x<<(16*j)
        W.append('0x%x'%v)
    return W
def load(fn):
    import gen
    (g,k,ors),_,ncl,tr,nodes,_,P=pickle.load(open(fn,'rb'))
    from tree import used
    S=set();used(tr,S);keep=[i-ncl for i in sorted(S) if i>=ncl];new={i:j for j,i in enumerate(keep)}
    def go(t):
        if t[0]=='S':return('S',t[1] if t[1]<ncl else ncl+new[t[1]-ncl],[go(c) for c in t[2]])
        if t[0]=='C':return('C',t[1],t[2],[go(c) for c in t[3]])
        return t
    tr=go(tr);pts=[P[i] for i in keep];base,occ=gen.boards(g,ors);cl=gen.region(g,k)+base+[gen.point(g,occ,p) for p in pts]
    return g,k,ors,pts,stream(tr,cl)
# mirror of the Lean definitions, giving the literal clause list
def fadd(f,g):
    n=max(len(f),len(g));return [(f[i] if i<len(f) else 0)+(g[i] if i<len(g) else 0) for i in range(n)]
def fm(f):return [-x for x in f]
le=lambda f,g:fadd(g,fm(f)); lt=lambda f,g:fadd(le(f,g),[-1])
def barsAt(p,q,b,P):
    r,x,y=P;w=fadd(p,q);z=[]
    B=[[(z,w,z,z),(p,p,z,b)],[(b,b,z,w),(z,b,p,p)],[(z,w,b,b),(q,q,z,b)],[(z,z,z,w),(z,b,q,q)]][r]
    return [(fadd(c[0],x),fadd(c[1],x),fadd(c[2],y),fadd(c[3],y)) for c in B]
def wh(p,q,b,r):return (fadd(p,q),b) if r%2==0 else (b,fadd(p,q))
def miss(c,d):return [[lt(c[1],d[0])],[lt(d[1],c[0])],[lt(c[3],d[2])],[lt(d[3],c[2])]]
def hitF(c,d):return [le(c[0],d[1]),le(d[0],c[1]),le(c[2],d[3]),le(d[2],c[3])]
def fits(p,q,b,P):
    w,h=wh(p,q,b,P[0]);l=fadd(fadd(p,q),b);return [le([],P[1]),le([],P[2]),le(fadd(P[1],w),l),le(fadd(P[2],h),l)]
def cover(p,q,b,L,Q):
    w,h=wh(p,q,b,Q[0]);l=fadd(fadd(p,q),b)
    return [[lt(Q[1],[])],[lt(l,fadd(Q[1],w))],[lt(Q[2],[])],[lt(l,fadd(Q[2],h))]]+[hitF(c,d) for P in L for c in barsAt(p,q,b,P) for d in barsAt(p,q,b,Q)]
def jam(p,q,b,reg,L,pts):
    c=[list(x) for x in reg]+[[fits(p,q,b,P)] for P in L]
    for j in range(len(L)):
        for i in range(j):c+=[miss(x,y) for x in barsAt(p,q,b,L[i]) for y in barsAt(p,q,b,L[j])]
    return c+[cover(p,q,b,L,Q) for Q in pts]
def trim(f):
    f=list(f)
    while f and f[-1]==0:f.pop()
    return f
AT=[([0,0,0,1],[0,0,0,0,1]),([0]*5+[1],[0]*6+[1]),([0]*7+[1],[0]*8+[1])]
def lits(o):return '['+', '.join(map(lits,o))+']' if isinstance(o,(list,tuple)) else str(o)
import re
def region(g,k):
    src=open('../../lean/Jam/Regions.lean').read();m=re.search(r'def reg%s%d : List Clause :=\s*(\[.*?\])\n(?:/--|\nend)'%(g,k),src,re.S);return eval(m[1])
def pk(f):return sum(c<<(40*i) for i,c in enumerate(f))
def pz(x):return f'.ofNat 0x{x:x}' if x>=0 else f'.negSucc 0x{-x-1:x}'
def pcl(cl):return "[\n  "+',\n  '.join('['+', '.join('['+', '.join(pz(pk(f)) for f in al)+']' for al in c)+']' for c in cl)+"]\n"
def text2(fn):
    g,k,ors,pts,toks=load(fn);nm=f"{g}{k}_{''.join(map(str,ors))}"
    p=[] if g=='L' else [0,1];q=[0,1];b=[0,0,1];pts=[(r,trim(X),trim(Y)) for r,X,Y in pts]
    cl=jam(p,q,b,region(g,k),[(r,)+AT[i] for i,r in enumerate(ors)],pts)
    s=f"\ndef pts{nm} : List (Place Form) := [\n  "+',\n  '.join(f"({r}, {lits(X)}, {lits(Y)})" for r,X,Y in pts)+"]\n"
    s+=f"def cl{nm} : List (List (List Int)) := "+pcl(cl)
    s+=f"def cert{nm} : List Nat := [\n  "+',\n  '.join(pack(toks))+"]\n"
    pl=', '.join(f"at{i} {r}" for i,r in enumerate(ors))
    s+=f"theorem ok{nm} : NoJam p{g} vA vB reg{g}{k} [{pl}] pts{nm} :=\n  ⟨by decide +kernel, cl{nm}, cert{nm}, by decide +kernel, by decide +kernel, by decide +kernel⟩\n"
    return s,len(toks)
