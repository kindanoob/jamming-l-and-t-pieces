"""Writes the Lean files with the lower bound certificates, after gen.py. Usage: python mkfiles.py L (or T)"""
import exp,itertools,glob,sys
g=sys.argv[1]
def w(nm,imp,body,doc):open(('../../lean/Jam/' if nm[:2]=='No' else '../../lean/Jam/Cert/')+nm+'.lean','w').write(''.join(f"import Jam.{'Cert.' if i[:4]=='Cert' else ''}{i}\n" for i in imp)+f'/-! # {doc} Written by a program. -/\nset_option maxRecDepth 100000\nnamespace Jam\n'+body+'\nend Jam\n')
names=[]
b=''
for k in (1,2):
    for o in itertools.combinations_with_replacement(range(4),k):b+=exp.text2(f"c_{g}{k}_{''.join(map(str,o))}.pkl")[0]
w(f'Cert{g}12',['Regions'],b,f'{g} pieces: certificates against jams with one or two pieces.');names.append(f'Cert{g}12')
for o in itertools.combinations_with_replacement(range(4),3):
    t=''.join(map(str,o));w(f'Cert{g}3_{t}',['Regions'],exp.text2(f'c_{g}3_{t}.pkl')[0],f'{g} pieces: certificate against jams with three pieces, orientations {", ".join(t)}.');names.append(f'Cert{g}3_{t}')
s=f"/-- A jam with one, two or three pieces is impossible where the formula says so. -/\n"
for k in (1,2,3):
    O=list(itertools.combinations_with_replacement(range(4),k));v=[f'r{i}' for i in range(k)]
    hyp=' '.join([f'({v[i]} ≤ {v[i+1]})'.replace('(',f'(h{i} : ') for i in range(k-1)]+[f'(h : {v[-1]} < 4)'])
    s+=f"theorem no{g}{k} ({' '.join(v)} : Nat) {hyp} :\n    ∃ pts, NoJam p{g} vA vB reg{g}{k} [{', '.join(f'at{i} r{i}' for i in range(k))}] pts := by\n"
    for i in range(k): s+=f"  have c{i} : r{i} = 0 ∨ r{i} = 1 ∨ r{i} = 2 ∨ r{i} = 3 := by omega\n"
    for i in range(k): s+=("  " if i==0 else " <;> ")+f"rcases c{i} with rfl | rfl | rfl | rfl"
    s+="\n"
    for o in itertools.product(range(4),repeat=k):
        s+=f"  · exact ⟨_, ok{g}{k}_{''.join(map(str,o))}⟩\n" if list(o)==sorted(o) else "  · omega\n"
w(f'No{g}',names,s,f'{g} pieces: all lower bound certificates together.')
print(' '.join(names))
