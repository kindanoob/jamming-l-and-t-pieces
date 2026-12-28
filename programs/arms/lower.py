"""Writes lean/Jam/Cert/Arms*.lean from the trees c_*.pkl made by trees.py. Long trees are cut into
parts, so that Lean needs less memory."""
import pickle,sys
from forms import *
from trees import *
LIM=1200
def toks(t,cl,ctx,holes):
    """like exp.stream, with holes; ctx = list of forms, newest block first"""
    if t[0]=='L':
        C=ctx[1];out=[0,len(t[1])]   # positions: absolute (oldest block first) -> list position
        bl=ctx[0]
        for c,i in t[1]:
            k=0;st=0
            while i>=st+bl[k]:st+=bl[k];k+=1
            out+=[c,sum(bl[k+1:])+(i-st)]
        return out
    if id(t) in holes:return [2,holes[id(t)]]
    out=[1,t[1]]
    for al,ch in zip(cl[t[1]],t[2]):out+=toks(ch,cl,(ctx[0]+[len(al)],list(al)+ctx[1]),holes)
    return out
def one(o):
    ors,pts,ncl,tr=pickle.load(open(f'c_{o}.pkl','rb'))
    S=set();used(tr,S);keep=sorted(i-ncl for i in S if i>=ncl);new={i:j for j,i in enumerate(keep)}
    def go(t):
        if t[0]=='S':return('S',t[1] if t[1]<ncl else ncl+new[t[1]-ncl],[go(c) for c in t[2]])
        if t[0]=='C':return(*t[:3],[go(c) for c in t[3]])
        return t
    pt=[(r,trim(X),trim(Y)) for r,X,Y in (pts[i] for i in keep)];cl=clauses(ors,pt)
    tr,cuts,cl=cutout(go(tr),cl);k=len(ors);D=['aAt0','aAt1','aAt2'];size={}
    def sz(t):size[id(t)]=n=1+sum(map(sz,t[2])) if t[0]=='S' else 1;return n
    total=sz(tr);parts=[]
    def cutp(t,ctx):
        if t[0]!='S':return
        if size[id(t)]<=LIM:
            if size[id(t)]>40 and ctx[1]:parts.append((t,ctx))
            return
        for al,ch in zip(cl[t[1]],t[2]):cutp(ch,(ctx[0]+[len(al)],list(al)+ctx[1]))
    cutp(tr,([],[]));holes={id(t):i for i,(t,_) in enumerate(parts)}
    reg={1:'aDom',2:'aDom ++ outTwo',3:'aDom ++ (outTwo ++ outThree)'}[k];od=order(ors)
    if od:reg=f'({reg}) ++ {lits(od)}'
    L=lambda tk:'[\n  '+',\n  '.join(pack(tk))+']'
    s=f"\ndef ptsA{o} : List (Place Form) := [\n  "+',\n  '.join(f"({r}, {lits(X)}, {lits(Y)})" for r,X,Y in pt)+"]\n"
    s+=f"def clA{o} : List (List (List Int)) := "+pcl(cl);H=[]
    for i,(t,ctx) in enumerate(parts):
        c='['+', '.join(pz(pk(f)) for f in ctx[1])+']';H.append(c)
        s+=f"def ctxA{o}_{i} : List Int := {c}\ntheorem partA{o}_{i} : Closed clA{o} ctxA{o}_{i} := closed_of_run {L(toks(t,cl,ctx,{}))} (by decide +kernel)\n"
    names=', '.join(f'ctxA{o}_{i}' for i in range(len(parts)));top=toks(tr,cl,([],[]),holes)
    s+=f"theorem holesA{o} : ∀ D ∈ [{names}], Closed clA{o} D := by\n"+("  simp only [List.forall_mem_cons]\n  exact ⟨"+', '.join(f'partA{o}_{i}' for i in range(len(parts)))+", by intro D hD; cases hD⟩\n" if parts else "  intro D hD; cases hD\n")
    s+=f"theorem noA{o} : NoJam' aP aQ aB ({reg}) [{', '.join(f'{D[i]} {r}' for i,r in enumerate(ors))}] ptsA{o} :=\n  ⟨by decide +kernel, contra_of_parts (pcl := clA{o}) {lits(cuts)} [{names}] {L(top)}\n    (by decide +kernel) (by decide +kernel) holesA{o} (by decide +kernel)⟩\n"
    print(o,'nodes',total,'cuts',len(cuts),'points',len(pt),'parts',len(parts),'top',len(top));return s
for nm,O in (('Arms12',['0','00','01','02']),)+tuple((f'Arms3_{o}',[o]) for o in ('000','001','002','003','012')):
    if len(sys.argv)>1 and nm not in sys.argv[1:]:continue
    open(f'../../lean/Jam/Cert/{nm}.lean','w').write('import Jam.ArmsLower\n/-! # Unequal arms: certificates against jams with fewer pieces. Written by programs/arms/lower.py. -/\nset_option maxRecDepth 100000\nnamespace Jam\n'+''.join(map(one,O))+'\nend Jam\n')
