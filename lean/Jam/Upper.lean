import Jam.Cert.Layouts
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
  have := free_sound [s, t, x, y, h] ((hr r hr4).sound _) (hz x y) (by rw [hp, hq, hb, e]; exact hf)
  rw [hp, hq, hb, e, hM] at this
  exact this

theorem four {F : Nat → Prop} (h0 : F 0) (h1 : F 1) (h2 : F 2) (h3 : F 3) : ∀ r, r < 4 → F r := by
  intro r hr
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> assumption

theorem goodL_eq (a b : Int) (z0 : 0 ≤ a-1) (z1 : 0 ≤ b-a) (z2 : 0 ≤ a-b) :
    Good 0 a b [(0, a-1, 0), (0, a, a)] := by
  refine good_layout a b 0 (p := pL) (q := vA) (b := vB) (zone := zoneL_eq) (L := layL_eq)
    (by intro x y; simp [ev, pL, pT, vA]) (by intro x y; simp [ev, vA]) (by intro x y; simp [ev, vB])
    ?_ ?_ (four freeL_eq0 freeL_eq1 freeL_eq2 freeL_eq3) ?_ ?_
  · intro x y; simp [layL_eq, evPlace, ev] <;> omega
  · intro x y; simp [zoneL_eq, Holds, AllNonneg, ev] <;> omega
  · simp [Fits, wd, ht] <;> omega
  · simp [Hits, barsAt, bars, shift, hit]
    repeat' apply And.intro
    all_goals (intros; omega)

theorem goodL_succ (a b : Int) (z0 : 0 ≤ a-1) (z1 : 0 ≤ b-a-1) (z2 : 0 ≤ a+1-b) :
    Good 0 a b [(0, 0, a), (0, b, a)] := by
  refine good_layout a b 0 (p := pL) (q := vA) (b := vB) (zone := zoneL_succ) (L := layL_succ)
    (by intro x y; simp [ev, pL, pT, vA]) (by intro x y; simp [ev, vA]) (by intro x y; simp [ev, vB])
    ?_ ?_ (four freeL_succ0 freeL_succ1 freeL_succ2 freeL_succ3) ?_ ?_
  · intro x y; simp [layL_succ, evPlace, ev] <;> omega
  · intro x y; simp [zoneL_succ, Holds, AllNonneg, ev] <;> omega
  · simp [Fits, wd, ht] <;> omega
  · simp [Hits, barsAt, bars, shift, hit]
    repeat' apply And.intro
    all_goals (intros; omega)

theorem goodL_one3 (a b : Int) (z0 : 0 ≤ a-1) (z1 : 0 ≤ 1-a) (z2 : 0 ≤ b-3) (z3 : 0 ≤ 3-b) :
    Good 0 a b [(0, 1, 0), (2, 2, 1)] := by
  refine good_layout a b 0 (p := pL) (q := vA) (b := vB) (zone := zoneL_one3) (L := layL_one3)
    (by intro x y; simp [ev, pL, pT, vA]) (by intro x y; simp [ev, vA]) (by intro x y; simp [ev, vB])
    ?_ ?_ (four freeL_one30 freeL_one31 freeL_one32 freeL_one33) ?_ ?_
  · intro x y; simp [layL_one3, evPlace, ev] <;> omega
  · intro x y; simp [zoneL_one3, Holds, AllNonneg, ev] <;> omega
  · simp [Fits, wd, ht] <;> omega
  · simp [Hits, barsAt, bars, shift, hit]
    repeat' apply And.intro
    all_goals (intros; omega)

theorem goodL_one5 (a b : Int) (z0 : 0 ≤ a-1) (z1 : 0 ≤ 1-a) (z2 : 0 ≤ b-5) (z3 : 0 ≤ 5-b) :
    Good 0 a b [(0, 0, 0), (1, 1, 2), (3, 1, 4)] := by
  refine good_layout a b 0 (p := pL) (q := vA) (b := vB) (zone := zoneL_one5) (L := layL_one5)
    (by intro x y; simp [ev, pL, pT, vA]) (by intro x y; simp [ev, vA]) (by intro x y; simp [ev, vB])
    ?_ ?_ (four freeL_one50 freeL_one51 freeL_one52 freeL_one53) ?_ ?_
  · intro x y; simp [layL_one5, evPlace, ev] <;> omega
  · intro x y; simp [zoneL_one5, Holds, AllNonneg, ev] <;> omega
  · simp [Fits, wd, ht] <;> omega
  · simp [Hits, barsAt, bars, shift, hit]
    repeat' apply And.intro
    all_goals (intros; omega)

theorem goodL_mid (a b : Int) (z0 : 0 ≤ a-1) (z1 : 0 ≤ b-a-2) (z2 : 0 ≤ 2*a+1-b) :
    Good 0 a b [(0, b-a-2, 0), (0, b-a-1, a), (0, b, a)] := by
  refine good_layout a b 0 (p := pL) (q := vA) (b := vB) (zone := zoneL_mid) (L := layL_mid)
    (by intro x y; simp [ev, pL, pT, vA]) (by intro x y; simp [ev, vA]) (by intro x y; simp [ev, vB])
    ?_ ?_ (four freeL_mid0 freeL_mid1 freeL_mid2 freeL_mid3) ?_ ?_
  · intro x y; simp [layL_mid, evPlace, ev] <;> omega
  · intro x y; simp [zoneL_mid, Holds, AllNonneg, ev] <;> omega
  · simp [Fits, wd, ht] <;> omega
  · simp [Hits, barsAt, bars, shift, hit]
    repeat' apply And.intro
    all_goals (intros; omega)

theorem goodL_edge (a b : Int) (z0 : 0 ≤ a-1) (z1 : 0 ≤ b-2*a-2) (z2 : 0 ≤ 2*a+2-b) :
    Good 0 a b [(0, a-1, 0), (3, a, b), (1, a, a+1)] := by
  refine good_layout a b 0 (p := pL) (q := vA) (b := vB) (zone := zoneL_edge) (L := layL_edge)
    (by intro x y; simp [ev, pL, pT, vA]) (by intro x y; simp [ev, vA]) (by intro x y; simp [ev, vB])
    ?_ ?_ (four freeL_edge0 freeL_edge1 freeL_edge2 freeL_edge3) ?_ ?_
  · intro x y; simp [layL_edge, evPlace, ev] <;> omega
  · intro x y; simp [zoneL_edge, Holds, AllNonneg, ev] <;> omega
  · simp [Fits, wd, ht] <;> omega
  · simp [Hits, barsAt, bars, shift, hit]
    repeat' apply And.intro
    all_goals (intros; omega)

theorem goodL_far (a b : Int) (z0 : 0 ≤ a-1) (z1 : 0 ≤ b-2*a-3) :
    Good 0 a b [(0, a-1, a), (1, 0, a-1), (2, b-a+1, 0), (3, a, b-a+1)] := by
  refine good_layout a b 0 (p := pL) (q := vA) (b := vB) (zone := zoneL_far) (L := layL_far)
    (by intro x y; simp [ev, pL, pT, vA]) (by intro x y; simp [ev, vA]) (by intro x y; simp [ev, vB])
    ?_ ?_ (four freeL_far0 freeL_far1 freeL_far2 freeL_far3) ?_ ?_
  · intro x y; simp [layL_far, evPlace, ev] <;> omega
  · intro x y; simp [zoneL_far, Holds, AllNonneg, ev] <;> omega
  · simp [Fits, wd, ht] <;> omega
  · simp [Hits, barsAt, bars, shift, hit]
    repeat' apply And.intro
    all_goals (intros; omega)

theorem goodT_wide4 (a b : Int) (z0 : 0 ≤ b-1) (z1 : 0 ≤ a-2*b-2) :
    Good a a b [(0, 0, b-1), (1, 2*a+1-b, 0), (2, b, 2*a+1-b), (3, b-1, b)] := by
  refine good_layout a b 0 (p := pT) (q := vA) (b := vB) (zone := zoneT_wide4) (L := layT_wide4)
    (by intro x y; simp [ev, pL, pT, vA]) (by intro x y; simp [ev, vA]) (by intro x y; simp [ev, vB])
    ?_ ?_ (four freeT_wide40 freeT_wide41 freeT_wide42 freeT_wide43) ?_ ?_
  · intro x y; simp [layT_wide4, evPlace, ev] <;> omega
  · intro x y; simp [zoneT_wide4, Holds, AllNonneg, ev] <;> omega
  · simp [Fits, wd, ht] <;> omega
  · simp [Hits, barsAt, bars, shift, hit]
    repeat' apply And.intro
    all_goals (intros; omega)

theorem goodT_tall4 (a b : Int) (z0 : 0 ≤ a-1) (z1 : 0 ≤ b-6*a-3) :
    Good a a b [(0, 0, a-1), (1, a+1, 0), (2, b, a+1), (3, a-1, b)] := by
  refine good_layout a b 0 (p := pT) (q := vA) (b := vB) (zone := zoneT_tall4) (L := layT_tall4)
    (by intro x y; simp [ev, pL, pT, vA]) (by intro x y; simp [ev, vA]) (by intro x y; simp [ev, vB])
    ?_ ?_ (four freeT_tall40 freeT_tall41 freeT_tall42 freeT_tall43) ?_ ?_
  · intro x y; simp [layT_tall4, evPlace, ev] <;> omega
  · intro x y; simp [zoneT_tall4, Holds, AllNonneg, ev] <;> omega
  · simp [Fits, wd, ht] <;> omega
  · simp [Hits, barsAt, bars, shift, hit]
    repeat' apply And.intro
    all_goals (intros; omega)

theorem goodT_eq (a b : Int) (z0 : 0 ≤ a-1) (z1 : 0 ≤ b-a) (z2 : 0 ≤ a-b) :
    Good a a b [(0, 0, a-1), (0, b, 2*a)] := by
  refine good_layout a b 0 (p := pT) (q := vA) (b := vB) (zone := zoneT_eq) (L := layT_eq)
    (by intro x y; simp [ev, pL, pT, vA]) (by intro x y; simp [ev, vA]) (by intro x y; simp [ev, vB])
    ?_ ?_ (four freeT_eq0 freeT_eq1 freeT_eq2 freeT_eq3) ?_ ?_
  · intro x y; simp [layT_eq, evPlace, ev] <;> omega
  · intro x y; simp [zoneT_eq, Holds, AllNonneg, ev] <;> omega
  · simp [Fits, wd, ht] <;> omega
  · simp [Hits, barsAt, bars, shift, hit]
    repeat' apply And.intro
    all_goals (intros; omega)

theorem goodT_wide2 (a b : Int) (z0 : 0 ≤ b-1) (z1 : 0 ≤ a-b-1) (z2 : 0 ≤ 3*b+1-2*a) :
    Good a a b [(0, 0, b), (2, b, 2*a-b)] := by
  refine good_layout a b 0 (p := pT) (q := vA) (b := vB) (zone := zoneT_wide2) (L := layT_wide2)
    (by intro x y; simp [ev, pL, pT, vA]) (by intro x y; simp [ev, vA]) (by intro x y; simp [ev, vB])
    ?_ ?_ (four freeT_wide20 freeT_wide21 freeT_wide22 freeT_wide23) ?_ ?_
  · intro x y; simp [layT_wide2, evPlace, ev] <;> omega
  · intro x y; simp [zoneT_wide2, Holds, AllNonneg, ev] <;> omega
  · simp [Fits, wd, ht] <;> omega
  · simp [Hits, barsAt, bars, shift, hit]
    repeat' apply And.intro
    all_goals (intros; omega)

theorem goodT_mid2 (a b : Int) (z0 : 0 ≤ a-1) (z1 : 0 ≤ b-a-1) (z2 : 0 ≤ 2*a-1-b) :
    Good a a b [(0, b-a, a-1), (2, a, a)] := by
  refine good_layout a b 0 (p := pT) (q := vA) (b := vB) (zone := zoneT_mid2) (L := layT_mid2)
    (by intro x y; simp [ev, pL, pT, vA]) (by intro x y; simp [ev, vA]) (by intro x y; simp [ev, vB])
    ?_ ?_ (four freeT_mid20 freeT_mid21 freeT_mid22 freeT_mid23) ?_ ?_
  · intro x y; simp [layT_mid2, evPlace, ev] <;> omega
  · intro x y; simp [zoneT_mid2, Holds, AllNonneg, ev] <;> omega
  · simp [Fits, wd, ht] <;> omega
  · simp [Hits, barsAt, bars, shift, hit]
    repeat' apply And.intro
    all_goals (intros; omega)

theorem goodT_double2 (a b : Int) (z0 : 0 ≤ a-1) (z1 : 0 ≤ b-2*a) (z2 : 0 ≤ 2*a+1-b) :
    Good a a b [(0, a, a-1), (1, a, b)] := by
  refine good_layout a b 0 (p := pT) (q := vA) (b := vB) (zone := zoneT_double2) (L := layT_double2)
    (by intro x y; simp [ev, pL, pT, vA]) (by intro x y; simp [ev, vA]) (by intro x y; simp [ev, vB])
    ?_ ?_ (four freeT_double20 freeT_double21 freeT_double22 freeT_double23) ?_ ?_
  · intro x y; simp [layT_double2, evPlace, ev] <;> omega
  · intro x y; simp [zoneT_double2, Holds, AllNonneg, ev] <;> omega
  · simp [Fits, wd, ht] <;> omega
  · simp [Hits, barsAt, bars, shift, hit]
    repeat' apply And.intro
    all_goals (intros; omega)

theorem goodT_tall2 (a b : Int) (z0 : 0 ≤ a-1) (z1 : 0 ≤ b-3*a-1) (z2 : 0 ≤ 4*a+1-b) :
    Good a a b [(0, a, 2*a), (2, b-a, 0)] := by
  refine good_layout a b 0 (p := pT) (q := vA) (b := vB) (zone := zoneT_tall2) (L := layT_tall2)
    (by intro x y; simp [ev, pL, pT, vA]) (by intro x y; simp [ev, vA]) (by intro x y; simp [ev, vB])
    ?_ ?_ (four freeT_tall20 freeT_tall21 freeT_tall22 freeT_tall23) ?_ ?_
  · intro x y; simp [layT_tall2, evPlace, ev] <;> omega
  · intro x y; simp [zoneT_tall2, Holds, AllNonneg, ev] <;> omega
  · simp [Fits, wd, ht] <;> omega
  · simp [Hits, barsAt, bars, shift, hit]
    repeat' apply And.intro
    all_goals (intros; omega)

theorem goodT_wide3x (a b : Int) (z0 : 0 ≤ b-1) (z1 : 0 ≤ a-2*b-1) (z2 : 0 ≤ 2*b+1-a) :
    Good a a b [(0, 0, b), (0, 0, 2*a), (2, b, 2*b+1)] := by
  refine good_layout a b 0 (p := pT) (q := vA) (b := vB) (zone := zoneT_wide3x) (L := layT_wide3x)
    (by intro x y; simp [ev, pL, pT, vA]) (by intro x y; simp [ev, vA]) (by intro x y; simp [ev, vB])
    ?_ ?_ (four freeT_wide3x0 freeT_wide3x1 freeT_wide3x2 freeT_wide3x3) ?_ ?_
  · intro x y; simp [layT_wide3x, evPlace, ev] <;> omega
  · intro x y; simp [zoneT_wide3x, Holds, AllNonneg, ev] <;> omega
  · simp [Fits, wd, ht] <;> omega
  · simp [Hits, barsAt, bars, shift, hit]
    repeat' apply And.intro
    all_goals (intros; omega)

theorem goodT_wide3 (a b : Int) (z0 : 0 ≤ b-1) (z1 : 0 ≤ 2*a-3*b-2) (z2 : 0 ≤ 2*b-a) :
    Good a a b [(0, 0, 2*a-3*b-2), (0, b, 2*a-2*b-1), (2, 0, 2*a-b)] := by
  refine good_layout a b 0 (p := pT) (q := vA) (b := vB) (zone := zoneT_wide3) (L := layT_wide3)
    (by intro x y; simp [ev, pL, pT, vA]) (by intro x y; simp [ev, vA]) (by intro x y; simp [ev, vB])
    ?_ ?_ (four freeT_wide30 freeT_wide31 freeT_wide32 freeT_wide33) ?_ ?_
  · intro x y; simp [layT_wide3, evPlace, ev] <;> omega
  · intro x y; simp [zoneT_wide3, Holds, AllNonneg, ev] <;> omega
  · simp [Fits, wd, ht] <;> omega
  · simp [Hits, barsAt, bars, shift, hit]
    repeat' apply And.intro
    all_goals (intros; omega)

theorem goodT_mid3 (a b : Int) (z0 : 0 ≤ a-1) (z1 : 0 ≤ b-2*a-2) (z2 : 0 ≤ 3*a-b) :
    Good a a b [(0, 0, 0), (0, a+1, 2*a), (2, 2*a+2, 0)] := by
  refine good_layout a b 0 (p := pT) (q := vA) (b := vB) (zone := zoneT_mid3) (L := layT_mid3)
    (by intro x y; simp [ev, pL, pT, vA]) (by intro x y; simp [ev, vA]) (by intro x y; simp [ev, vB])
    ?_ ?_ (four freeT_mid30 freeT_mid31 freeT_mid32 freeT_mid33) ?_ ?_
  · intro x y; simp [layT_mid3, evPlace, ev] <;> omega
  · intro x y; simp [zoneT_mid3, Holds, AllNonneg, ev] <;> omega
  · simp [Fits, wd, ht] <;> omega
  · simp [Hits, barsAt, bars, shift, hit]
    repeat' apply And.intro
    all_goals (intros; omega)

theorem goodT_tall3 (a b h : Int) (z0 : 0 ≤ a-1) (z1 : 0 ≤ b-4*a-2) (z2 : 0 ≤ 6*a+2-b) (z3 : 0 ≤ b-2*h) (z4 : 0 ≤ 2*h+1-b) :
    Good a a b [(0, a, 2*a), (0, b-a, 2*a), (2, h, 0)] := by
  refine good_layout a b h (p := pT) (q := vA) (b := vB) (zone := zoneT_tall3) (L := layT_tall3)
    (by intro x y; simp [ev, pL, pT, vA]) (by intro x y; simp [ev, vA]) (by intro x y; simp [ev, vB])
    ?_ ?_ (four freeT_tall30 freeT_tall31 freeT_tall32 freeT_tall33) ?_ ?_
  · intro x y; simp [layT_tall3, evPlace, ev] <;> omega
  · intro x y; simp [zoneT_tall3, Holds, AllNonneg, ev] <;> omega
  · simp [Fits, wd, ht] <;> omega
  · simp [Hits, barsAt, bars, shift, hit]
    repeat' apply And.intro
    all_goals (intros; omega)

end Jam
