import Jam.Check
/-!
# Bars, corners and the clauses

A piece with left arm `p`, right arm `q` and stem `b` consists of two bars. The L piece is the case
`p = 0`, the T piece the case `p = q`. A placement is given by its orientation `r` (0 to 3) and the
smallest coordinates `(x, y)` of its cells. Everything here is written twice: with linear forms, for
the checker, and with whole numbers, for the proof. `Ops` lets one definition serve for both.
-/
namespace Jam

/-- First and last column, first and last row of a bar. -/
abbrev Bar (α : Type) := α × α × α × α

/-- Width minus 1 of a placement. -/
def wd {α : Type} (add : α → α → α) (p q b : α) (r : Nat) : α :=
  bif r % 2 == 0 then add p q else b
/-- Height minus 1 of a placement. -/
def ht {α : Type} (add : α → α → α) (p q b : α) (r : Nat) : α :=
  bif r % 2 == 0 then b else add p q

/-- The two bars of orientation `r`, with smallest coordinates 0. -/
def bars {α : Type} (add : α → α → α) (z p q b : α) : Nat → List (Bar α)
  | 0 => [(z, add p q, z, z), (p, p, z, b)]
  | 1 => [(b, b, z, add p q), (z, b, p, p)]
  | 2 => [(z, add p q, b, b), (q, q, z, b)]
  | _ => [(z, z, z, add p q), (z, b, q, q)]

def shift {α : Type} (add : α → α → α) (x y : α) (c : Bar α) : Bar α :=
  (add c.1 x, add c.2.1 x, add c.2.2.1 y, add c.2.2.2 y)

/-- `f ≤ g` as a form that must be at least 0. -/
def le (f g : Form) : Form := fadd g (fmul (-1) f)
/-- `f < g`. -/
def lt (f g : Form) : Form := fadd (le f g) [-1]

theorem ev_le (env : List Int) (f g : Form) : 0 ≤ ev env (le f g) ↔ ev env f ≤ ev env g := by
  rw [le, ev_fadd, ev_fmul]; omega
theorem ev_lt (vs : List Int) (f g : Form) :
    0 ≤ ev (1 :: vs) (lt f g) ↔ ev (1 :: vs) f < ev (1 :: vs) g := by
  rw [lt, ev_fadd, le, ev_fadd, ev_fmul]; simp only [ev]; omega

/-- Two bars share a cell. -/
def hit (c d : Bar Int) : Prop := c.1 ≤ d.2.1 ∧ d.1 ≤ c.2.1 ∧ c.2.2.1 ≤ d.2.2.2 ∧ d.2.2.1 ≤ c.2.2.2

def hitForms (c d : Bar Form) : List Form :=
  [le c.1 d.2.1, le d.1 c.2.1, le c.2.2.1 d.2.2.2, le d.2.2.1 c.2.2.2]
def missClause (c d : Bar Form) : Clause :=
  [[lt c.2.1 d.1], [lt d.2.1 c.1], [lt c.2.2.2 d.2.2.1], [lt d.2.2.2 c.2.2.1]]

def evBar (env : List Int) (c : Bar Form) : Bar Int :=
  (ev env c.1, ev env c.2.1, ev env c.2.2.1, ev env c.2.2.2)

theorem holds_miss (vs : List Int) (c d : Bar Form)
    (h : ¬ hit (evBar (1 :: vs) c) (evBar (1 :: vs) d)) : Holds (1 :: vs) (missClause c d) := by
  simp only [hit, evBar] at h
  simp only [Holds, missClause, AllNonneg, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, forall_eq, ev_lt]
  omega

theorem allNonneg_hit (vs : List Int) (c d : Bar Form)
    (h : hit (evBar (1 :: vs) c) (evBar (1 :: vs) d)) : AllNonneg (1 :: vs) (hitForms c d) := by
  simp only [hit, evBar] at h
  simp only [AllNonneg, hitForms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, ev_le]
  exact h

/-- A placement: orientation and smallest coordinates. -/
abbrev Place (α : Type) := Nat × α × α

def barsAt {α : Type} (add : α → α → α) (z p q b : α) (P : Place α) : List (Bar α) :=
  (bars add z p q b P.1).map (shift add P.2.1 P.2.2)

/-- The placement fits on the board whose last coordinate is `p + q + b`. -/
def Fits (p q b : Int) (P : Place Int) : Prop :=
  0 ≤ P.2.1 ∧ P.2.1 + wd (· + ·) p q b P.1 ≤ p + q + b ∧
  0 ≤ P.2.2 ∧ P.2.2 + ht (· + ·) p q b P.1 ≤ p + q + b

/-- Two placements share a cell. -/
def Hits (p q b : Int) (P Q : Place Int) : Prop :=
  ∃ c ∈ barsAt (· + ·) 0 p q b P, ∃ d ∈ barsAt (· + ·) 0 p q b Q, hit c d

def evPlace (env : List Int) (P : Place Form) : Place Int := (P.1, ev env P.2.1, ev env P.2.2)

section forms
variable (p q b : Form)

def last : Form := fadd (fadd p q) b

def fitsForms (P : Place Form) : List Form :=
  [le [] P.2.1, le [] P.2.2, le (fadd P.2.1 (wd fadd p q b P.1)) (last p q b),
   le (fadd P.2.2 (ht fadd p q b P.1)) (last p q b)]

/-- The placement `Q` does not fit, or it shares a cell with one of the placements in `L`. -/
def coverClause (L : List (Place Form)) (Q : Place Form) : Clause :=
  [lt Q.2.1 []] :: [lt (last p q b) (fadd Q.2.1 (wd fadd p q b Q.1))] ::
  [lt Q.2.2 []] :: [lt (last p q b) (fadd Q.2.2 (ht fadd p q b Q.1))] ::
  L.flatMap fun P => (barsAt fadd [] p q b P).flatMap fun c =>
    (barsAt fadd [] p q b Q).map fun d => hitForms c d

def missClauses (P Q : Place Form) : List Clause :=
  (barsAt fadd [] p q b P).flatMap fun c => (barsAt fadd [] p q b Q).map fun d => missClause c d

end forms

theorem ev_wd (env : List Int) (p q b : Form) (r : Nat) :
    ev env (wd fadd p q b r) = wd (· + ·) (ev env p) (ev env q) (ev env b) r := by
  unfold wd; cases r % 2 == 0 <;> simp [ev_fadd]
theorem ev_ht (env : List Int) (p q b : Form) (r : Nat) :
    ev env (ht fadd p q b r) = ht (· + ·) (ev env p) (ev env q) (ev env b) r := by
  unfold ht; cases r % 2 == 0 <;> simp [ev_fadd]

theorem ev_barsAt (env : List Int) (p q b : Form) (P : Place Form) :
    (barsAt fadd [] p q b P).map (evBar env) =
      barsAt (· + ·) 0 (ev env p) (ev env q) (ev env b) (evPlace env P) := by
  obtain ⟨r, x, y⟩ := P
  unfold barsAt bars evPlace
  dsimp only
  split <;> simp [shift, evBar, ev_fadd, ev_nil]

theorem fits_forms {vs : List Int} {p q b : Form} {P : Place Form}
    (h : Fits (ev (1 :: vs) p) (ev (1 :: vs) q) (ev (1 :: vs) b) (evPlace (1 :: vs) P)) :
    AllNonneg (1 :: vs) (fitsForms p q b P) := by
  simp only [Fits, evPlace] at h
  simp only [AllNonneg, fitsForms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, ev_le, ev_nil, ev_fadd, last, ev_wd, ev_ht]
  exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩

theorem cover_holds {vs : List Int} {p q b : Form} {L : List (Place Form)} {Q : Place Form}
    (h : Fits (ev (1 :: vs) p) (ev (1 :: vs) q) (ev (1 :: vs) b) (evPlace (1 :: vs) Q) →
      ∃ P ∈ L, Hits (ev (1 :: vs) p) (ev (1 :: vs) q) (ev (1 :: vs) b)
        (evPlace (1 :: vs) P) (evPlace (1 :: vs) Q)) :
    Holds (1 :: vs) (coverClause p q b L Q) := by
  by_cases hf : Fits (ev (1 :: vs) p) (ev (1 :: vs) q) (ev (1 :: vs) b) (evPlace (1 :: vs) Q)
  · obtain ⟨P, hP, c, hc, d, hd, hcd⟩ := h hf
    rw [← ev_barsAt] at hc hd
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hc
    obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hd
    refine ⟨hitForms c d, ?_, allNonneg_hit vs c d hcd⟩
    unfold coverClause
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ ?_)))
    exact List.mem_flatMap.2 ⟨P, hP, List.mem_flatMap.2 ⟨c, hc', List.mem_map.2 ⟨d, hd', rfl⟩⟩⟩
  · simp only [Fits, evPlace] at hf
    have : ev (1 :: vs) (lt Q.2.1 []) ≥ 0 ∨
        ev (1 :: vs) (lt (last p q b) (fadd Q.2.1 (wd fadd p q b Q.1))) ≥ 0 ∨
        ev (1 :: vs) (lt Q.2.2 []) ≥ 0 ∨
        ev (1 :: vs) (lt (last p q b) (fadd Q.2.2 (ht fadd p q b Q.1))) ≥ 0 := by
      simp only [ge_iff_le, ev_lt, ev_nil, ev_fadd, last, ev_wd, ev_ht]; omega
    have one : ∀ f, ev (1 :: vs) f ≥ 0 → AllNonneg (1 :: vs) [f] := by
      intro f hf g hg; rw [List.mem_singleton.1 hg]; exact hf
    unfold coverClause
    rcases this with h | h | h | h
    · exact ⟨_, List.mem_cons_self, one _ h⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, one _ h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), one _ h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)), one _ h⟩

theorem miss_holds {vs : List Int} {p q b : Form} {P Q : Place Form}
    (h : ¬ Hits (ev (1 :: vs) p) (ev (1 :: vs) q) (ev (1 :: vs) b)
      (evPlace (1 :: vs) P) (evPlace (1 :: vs) Q)) :
    ∀ c ∈ missClauses p q b P Q, Holds (1 :: vs) c := by
  intro cl hcl
  obtain ⟨c, hc, h2⟩ := List.mem_flatMap.1 hcl
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h2
  refine holds_miss vs c d fun hh => h ?_
  unfold Hits
  rw [← ev_barsAt, ← ev_barsAt]
  exact ⟨_, List.mem_map.2 ⟨c, hc, rfl⟩, _, List.mem_map.2 ⟨d, hd, rfl⟩, hh⟩

end Jam
