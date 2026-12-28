import Jam.Geo
/-!
# From an accepted certificate to "no jam with these pieces"
-/
namespace Jam

/-- The placements in `L` jam the board (whole-number version). -/
def Good (p q b : Int) (L : List (Place Int)) : Prop :=
  (∀ P ∈ L, P.1 < 4 ∧ Fits p q b P) ∧ L.Pairwise (fun P Q => ¬ Hits p q b P Q) ∧
    ∀ Q : Place Int, Q.1 < 4 → Fits p q b Q → ∃ P ∈ L, Hits p q b P Q

/-- All pairs, in the order the certificates use. -/
def pairClauses (p q b : Form) : List (Place Form) → List (Place Form) → List Clause
  | _, [] => []
  | before, P :: rest =>
    (before.flatMap fun B => missClauses p q b B P) ++ pairClauses p q b (before ++ [P]) rest

def jamClauses (p q b : Form) (region : List Clause) (L pts : List (Place Form)) : List Clause :=
  region ++ (L.map fun P => [fitsForms p q b P]) ++ pairClauses p q b [] L ++
    pts.map (coverClause p q b L)

/-- There is a certificate that the pieces `L` do not jam the board anywhere in `region`. -/
def NoJam (p q b : Form) (region : List Clause) (L pts : List (Place Form)) : Prop :=
  pts.all (fun Q => Nat.blt Q.1 4) = true ∧ Refuted (jamClauses p q b region L pts)

theorem pair_holds {vs : List Int} {p q b : Form} : ∀ (L before : List (Place Form)),
    (before ++ L).Pairwise (fun P Q => ¬ Hits (ev (1 :: vs) p) (ev (1 :: vs) q) (ev (1 :: vs) b)
      (evPlace (1 :: vs) P) (evPlace (1 :: vs) Q)) →
    ∀ c ∈ pairClauses p q b before L, Holds (1 :: vs) c
  | [], _, _, _, hc => by cases hc
  | P :: rest, before, h, c, hc => by
    unfold pairClauses at hc
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨B, hB, hc⟩ := List.mem_flatMap.1 hc
      exact miss_holds ((List.pairwise_append.1 h).2.2 B hB P List.mem_cons_self) c hc
    · refine pair_holds rest (before ++ [P]) ?_ c hc
      rw [List.append_assoc]; exact h

/-- For a jam, all the clauses hold. -/
theorem jam_holds {p q b : Form} {region : List Clause} {L pts : List (Place Form)}
    (hp : pts.all (fun Q => Nat.blt Q.1 4) = true) (vs : List Int)
    (hr : ∀ c ∈ region, Holds (1 :: vs) c)
    (hg : Good (ev (1 :: vs) p) (ev (1 :: vs) q) (ev (1 :: vs) b) (L.map (evPlace (1 :: vs)))) :
    ∀ c ∈ jamClauses p q b region L pts, Holds (1 :: vs) c := by
  obtain ⟨h1, h2, h3⟩ := hg
  rw [List.all_eq_true] at hp
  intro c hc
  unfold jamClauses at hc
  rcases List.mem_append.1 hc with hc | hc
  · rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_append.1 hc with hc | hc
      · exact hr c hc
      · obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hc
        exact ⟨_, List.mem_cons_self, fits_forms (h1 _ (List.mem_map.2 ⟨P, hP, rfl⟩)).2⟩
    · exact pair_holds L [] (by rw [List.nil_append]; exact List.pairwise_map.1 h2) c hc
  · obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hc
    refine cover_holds fun hf => ?_
    obtain ⟨P, hP, hh⟩ := h3 (evPlace (1 :: vs) Q) (Nat.le_of_ble_eq_true (hp Q hQ)) hf
    obtain ⟨P', hP', rfl⟩ := List.mem_map.1 hP
    exact ⟨P', hP', hh⟩

theorem NoJam.sound {p q b : Form} {region : List Clause} {L pts : List (Place Form)}
    (h : NoJam p q b region L pts) (vs : List Int)
    (hr : ∀ c ∈ region, Holds (1 :: vs) c)
    (hg : Good (ev (1 :: vs) p) (ev (1 :: vs) q) (ev (1 :: vs) b) (L.map (evPlace (1 :: vs)))) :
    False := h.2.sound vs (jam_holds h.1 vs hr hg)

theorem hits_symm {p q b : Int} {P Q : Place Int} (h : Hits p q b P Q) : Hits p q b Q P := by
  obtain ⟨c, hc, d, hd, h⟩ := h
  exact ⟨d, hd, c, hc, h.2.1, h.1, h.2.2.2, h.2.2.1⟩

theorem Good.perm {p q b : Int} {L M : List (Place Int)} (h : Good p q b L) (hp : L.Perm M) :
    Good p q b M := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun P hP => h1 P (hp.mem_iff.2 hP), ?_, fun Q hr hf => ?_⟩
  · exact (hp.pairwise_iff (fun h h' => h (hits_symm h'))).1 h2
  · obtain ⟨P, hP, hh⟩ := h3 Q hr hf
    exact ⟨P, hp.mem_iff.1 hP, hh⟩

/-- The pieces may be listed by increasing orientation. -/
theorem Good.sorted {p q b : Int} {L : List (Place Int)} (h : Good p q b L) :
    ∃ M, Good p q b M ∧ M.length = L.length ∧ M.Pairwise (fun P Q => P.1 ≤ Q.1) := by
  refine ⟨L.mergeSort (fun P Q => decide (P.1 ≤ Q.1)), h.perm (List.mergeSort_perm _ _).symm,
    List.length_mergeSort _, ?_⟩
  have := List.pairwise_mergeSort (le := fun P Q : Place Int => decide (P.1 ≤ Q.1))
    (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) L
  exact this.imp (by intro a b h; simpa using h)

/-- An empty board is not jammed. -/
theorem not_good_nil {p q b : Int} (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 0 ≤ b) : ¬ Good p q b [] := by
  intro h
  obtain ⟨P, hP, _⟩ := h.2.2 (0, 0, 0) (by decide) (by simp [Fits, wd, ht]; omega)
  cases hP

end Jam
