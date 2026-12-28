"""Certificates that the layouts leave no free place. Writes lean/Jam/Cert/Layouts.lean."""
import sys
import exp
from exp import *
from tree import *
from tree2 import Gen2
def F(**k): # a b h const
    v=[k.get('c',0),k.get('a',0),k.get('b',0),0,0,k.get('h',0)];return trim(v)
def ff(s): # parse small linear expression
    c=eval(s,{'a':0,'b':0,'h':0});v={x:eval(s,{y:int(y==x) for y in 'abh'})-c for x in 'abh'};return F(c=c,**v)
LAY=[ # name, zone (forms >=0), pieces
('L','eq',['a-1','b-a','a-b'],[(0,'a-1','0'),(0,'a','a')]),
('L','succ',['a-1','b-a-1','a+1-b'],[(0,'0','a'),(0,'b','a')]),
('L','one3',['a-1','1-a','b-3','3-b'],[(0,'1','0'),(2,'2','1')]),
('L','one5',['a-1','1-a','b-5','5-b'],[(0,'0','0'),(1,'1','2'),(3,'1','4')]),
('L','mid',['a-1','b-a-2','2*a+1-b'],[(0,'b-a-2','0'),(0,'b-a-1','a'),(0,'b','a')]),
('L','edge',['a-1','b-2*a-2','2*a+2-b'],[(0,'a-1','0'),(3,'a','b'),(1,'a','a+1')]),
('L','far',['a-1','b-2*a-3'],[(0,'a-1','a'),(1,'0','a-1'),(2,'b-a+1','0'),(3,'a','b-a+1')]),
('T','wide4',['b-1','a-2*b-2'],[(0,'0','b-1'),(1,'2*a+1-b','0'),(2,'b','2*a+1-b'),(3,'b-1','b')]),
('T','tall4',['a-1','b-6*a-3'],[(0,'0','a-1'),(1,'a+1','0'),(2,'b','a+1'),(3,'a-1','b')]),
('T','eq',['a-1','b-a','a-b'],[(0,'0','a-1'),(0,'b','2*a')]),
('T','wide2',['b-1','a-b-1','3*b+1-2*a'],[(0,'0','b'),(2,'b','2*a-b')]),
('T','mid2',['a-1','b-a-1','2*a-1-b'],[(0,'b-a','a-1'),(2,'a','a')]),
('T','double2',['a-1','b-2*a','2*a+1-b'],[(0,'a','a-1'),(1,'a','b')]),
('T','tall2',['a-1','b-3*a-1','4*a+1-b'],[(0,'a','2*a'),(2,'b-a','0')]),
('T','wide3x',['b-1','a-2*b-1','2*b+1-a'],[(0,'0','b'),(0,'0','2*a'),(2,'b','2*b+1')]),
('T','wide3',['b-1','2*a-3*b-2','2*b-a'],[(0,'0','2*a-3*b-2'),(0,'b','2*a-2*b-1'),(2,'0','2*a-b')]),
('T','mid3',['a-1','b-2*a-2','3*a-b'],[(0,'0','0'),(0,'a+1','2*a'),(2,'2*a+2','0')]),
('T','tall3',['a-1','b-4*a-2','6*a+2-b','b-2*h','2*h+1-b'],[(0,'a','2*a'),(0,'b-a','2*a'),(2,'h','0')])]
def one(L):
    g,nm,zone,pcs=L;p=[] if g=='L' else [0,1];q=[0,1];b=[0,0,1]
    reg=[[[ff(z)]] for z in zone];P=[(r,ff(x),ff(y)) for r,x,y in pcs]
    s=f"\ndef zone{g}_{nm} : List Clause := {lits(reg)}\ndef lay{g}_{nm} : List (Place Form) := [{', '.join(f'({r}, {lits(x)}, {lits(y)})' for r,x,y in P)}]\n"
    n=0
    for r in range(4):
        Q=(r,)+AT[0]
        cl=reg+[[fits(p,q,b,Q)]]+[miss(x,y) for O in P for x in barsAt(p,q,b,O) for y in barsAt(p,q,b,Q)]
        pad=lambda f:tuple(list(f)+[0]*(6-len(f)))
        G=Gen2([[[pad(f) for f in al] for al in c] for c in cl],5);tr=G.run();tk=stream(tr,cl);n+=G.nodes
        s+=f"theorem free{g}_{nm}{r} : Refuted (freeClauses p{g} vA vB zone{g}_{nm} lay{g}_{nm} (at0 {r})) :=\n  ⟨"+pcl(cl).strip()+",\n  [\n  "+',\n  '.join(pack(tk))+"],\n  by decide +kernel, by decide +kernel, by decide +kernel⟩\n"
    return s,n
if __name__=='__main__':
    from concurrent.futures import ProcessPoolExecutor
    with ProcessPoolExecutor(2) as ex:R=list(ex.map(one,LAY))
    print([(l[0]+l[1],r[1]) for l,r in zip(LAY,R)])
    open('../../lean/Jam/Cert/Layouts.lean','w').write('import Jam.UpperBase\n/-! # The layouts, and certificates that they leave no free place. Written by up.py. -/\nset_option maxRecDepth 100000\nnamespace Jam\n'+''.join(r[0] for r in R)+'\nend Jam\n')
