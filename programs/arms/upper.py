"""Writes the layouts for unequal arms and their certificates: lean/Jam/ArmsRegions.lean,
ArmsCover.lean and Cert/Zones*.lean, from arms_layouts.json."""
import json
from forms import *
from tree2 import Gen2
from trees import G2,G3,dom,neg,f as F
p,q,b=[0,1],[0,0,1],[0,0,0,1]
NEW=([0]*4+[1],[0]*5+[1])
lt0=lambda f:lt(f,[])
def ref(cl,nv):
    pad=lambda f:tuple(list(f)+[0]*(nv+1-len(f)))
    G=Gen2([[[pad(f) for f in al] for al in c] for c in cl],nv);tr=G.run()
    tr,cuts,cl=cutout(tr,cl);tk=stream(tr,cl)
    return f"⟨{lits(cuts)}, "+pcl(cl).strip()+",\n  [\n  "+',\n  '.join(pack(tk))+"],\n  by decide +kernel, by decide +kernel, by decide +kernel⟩",G.nodes
def fitf(P):return fits(p,q,b,P)
def pairs(L):
    r=[]
    for i in range(len(L)):
        for j in range(i+1,len(L)):r+=[hitF(c,d) for c in barsAt(p,q,b,L[i]) for d in barsAt(p,q,b,L[j])]
    return r
def one(t):
    k,i,((o,X),R)=t;R=[trim(f) for f in R];L=[(r,trim(X[2*j]),trim(X[2*j+1])) for j,r in enumerate(o)];nm=f'{k}_{i}'
    s=f"\ndef zone{nm} : Zone := ({lits(R)},\n  [{', '.join(f'({r}, {lits(x)}, {lits(y)})' for r,x,y in L)}])\n"
    bad=[[lt0(f)] for P in L for f in fitf(P)]+pairs(L);a,n=ref([[R],bad],5)
    s+=f"theorem bad{nm} : Refuted' [[zone{nm}.1], badClause aP aQ aB zone{nm}.2] :=\n  {a}\n"
    for r in range(4):
        Q=(r,)+NEW;cl=[[R],[fitf(Q)]]+[miss(x,y) for O in L for x in barsAt(p,q,b,O) for y in barsAt(p,q,b,Q)];a,m=ref(cl,5);n+=m
        s+=f"theorem free{nm}_{r} : Refuted' (freeClauses aP aQ aB [[zone{nm}.1]] zone{nm}.2 (newAt {r})) :=\n  {a}\n"
    s+=f"theorem ok{nm} : ZoneOK zone{nm} :=\n  ⟨by decide +kernel, bad{nm}, four free{nm}_0 free{nm}_1 free{nm}_2 free{nm}_3⟩\n"
    return s,n
YES=lambda G:[[[F(e) for e in R] for R in G]]
def cover(k,Z):
    reg=dom+(YES(G2) if k==2 else YES(G3)+[neg(R) for R in G2] if k==3 else [neg(R) for R in G2+G3])
    cl=reg+[[[lt0(trim(f))] for f in R] for _,R in Z];a,n=ref(cl,3)
    rg={2:'aDom ++ [inTwo]',3:'aDom ++ inThree :: outTwo',4:'aDom ++ (outTwo ++ outThree)'}[k]
    return f"\ntheorem cover{k} : Refuted' (({rg}) ++ zones{k}.map outClause) :=\n  {a}\n",n
if __name__=='__main__':
    from concurrent.futures import ProcessPoolExecutor
    HD='/-! # Unequal arms: zones, layouts and their certificates. Written by programs/arms/upper.py. -/\nset_option maxRecDepth 100000\nnamespace Jam\n'
    Z={int(k):[(([c[0] for c in e['copies']],[f for c in e['copies'] for f in c[1:]]),e['zone']) for e in v] for k,v in json.load(open('../../arms_layouts.json')).items()};D='../../lean/Jam/Cert/'
    reg="import Jam.ArmsZones\n/-! # Unequal arms: the ranges of the sizes as clauses. Written by programs/arms/upper.py. -/\nnamespace Jam\n\n/-- `0 ≤ p ≤ q`, `1 ≤ q`, `1 ≤ b`. -/\n"
    reg+=f"def aDom : List Clause := {lits(dom)}\n"
    for n,G in (('Two',G2),('Three',G3)):
        reg+=f"def in{n} : Clause := {lits(YES(G)[0])}\ndef out{n} : List Clause := [\n  "+',\n  '.join(lits(neg(R)) for R in G)+"]\n"
    open('../../lean/Jam/ArmsRegions.lean','w').write(reg+"\nend Jam\n")
    names=[]
    with ProcessPoolExecutor(3) as ex:
        J=[(k,i,z) for k in Z for i,z in enumerate(Z[k])];R=list(ex.map(one,J));tot=sum(n for _,n in R)
    for k in Z:
        T=[s for (kk,_,_),(s,_) in zip(J,R) if kk==k]
        for a in range(0,len(T),10):
            nm=f'Zones{k}_{a//10}';open(D+nm+'.lean','w').write('import Jam.ArmsRegions\nimport Jam.Upper\n'+HD+''.join(T[a:a+10])+'\nend Jam\n');names.append(nm)
    s=''.join(f'import Jam.Cert.{n}\n' for n in names)+HD
    for k in Z:
        n=len(Z[k]);s+=f"\ndef zones{k} : List Zone := [{', '.join(f'zone{k}_{i}' for i in range(n))}]\n"
        s+=f"theorem zones{k}_ok : ∀ z ∈ zones{k}, ZoneOK z := by\n  simp only [zones{k}, List.forall_mem_cons]\n  exact ⟨{', '.join(f'ok{k}_{i}' for i in range(n))}, by intro z hz; cases hz⟩\n"
        s+=f"theorem zones{k}_short : zones{k}.all (fun z => shortZone z && z.2.length == {k}) = true := by decide +kernel\n"
        c,m=cover(k,Z[k]);s+=c;tot+=m
    open('../../lean/Jam/ArmsCover.lean','w').write(s+'\nend Jam\n');print('nodes',tot,names)
