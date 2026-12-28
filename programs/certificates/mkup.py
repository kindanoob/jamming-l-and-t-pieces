"""Writes lean/Jam/Upper.lean."""
from up import LAY
s='''import Jam.Cert.Layouts
import Jam.Cells
/-!
# The layouts jam the board. The list of layouts at the end is written by a program.
-/
set_option linter.unusedSimpArgs false
namespace Jam

theorem good_layout {p q b : Form} {zone : List Clause} {L : List (Place Form)} {P Q B : Int}
    {M : List (Place Int)} (s t h : Int)
    (hp : ∀ x y, ev [1, s, t, x, y, h] p = P) (hq : ∀ x y, ev [1, s, t, x, y, h] q = Q)
    (hb : ∀ x y, ev [1, s, t, x, y, h] b = B)
    (hM : ∀ x y, L.map (evPlace [1, s, t, x, y, h]) = M)
    (hz : ∀ x y, ∀ c ∈ zone, Holds [1, s, t, x, y, h] c)
    (hr : ∀ r, r < 4 → Refuted (freeClauses p q b zone L (at0 r)))
    (h1 : ∀ R ∈ M, R.1 < 4 ∧ Fits P Q B R) (h2 : M.Pairwise (fun R S => ¬ Hits P Q B R S)) :
    Good P Q B M := by
  refine ⟨h1, h2, ?_⟩
  rintro ⟨r, x, y⟩ hr4 hf
  have e : evPlace [1, s, t, x, y, h] (at0 r) = (r, x, y) := by simp [evPlace, at0, ev]
  have := free_sound (hr r hr4) [s, t, x, y, h] (hz x y) (by rw [hp, hq, hb, e]; exact hf)
  rw [hp, hq, hb, e, hM] at this
  exact this

theorem four {F : Nat → Prop} (h0 : F 0) (h1 : F 1) (h2 : F 2) (h3 : F 3) : ∀ r, r < 4 → F r := by
  intro r hr
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> assumption
'''
for g,nm,zone,pcs in LAY:
    n=g+'_'+nm;p='0' if g=='L' else 'a'
    hs=' '.join(f"(z{i} : 0 ≤ {z})" for i,z in enumerate(zone));hh=' h' if any('h' in z for z in zone) else ''
    s+=f"\ntheorem good{n} (a b{hh} : Int) {hs} :\n    Good {p} a b [{', '.join(f'({r}, {x}, {y})' for r,x,y in pcs)}] := by\n"
    s+=f"  refine good_layout a b {'h' if hh else '0'} (p := p{g}) (q := vA) (b := vB) (zone := zone{n}) (L := lay{n})\n    (by intro x y; simp [ev, pL, pT, vA]) (by intro x y; simp [ev, vA]) (by intro x y; simp [ev, vB])\n    ?_ ?_ (four free{n}0 free{n}1 free{n}2 free{n}3) ?_ ?_\n"
    s+=f"  · intro x y; simp [lay{n}, evPlace, ev] <;> omega\n"
    s+=f"  · intro x y; simp [zone{n}, Holds, AllNonneg, ev] <;> omega\n"
    s+=f"  · simp [Fits, wd, ht] <;> omega\n  · simp [Hits, barsAt, bars, shift, hit]\n    repeat' apply And.intro\n    all_goals (intros; omega)\n"
s+='\nend Jam\n'
open('../../lean/Jam/Upper.lean','w').write(s)
