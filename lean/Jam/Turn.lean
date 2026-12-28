import Jam.Lower
/-!
# Turning the whole board, and sorting

A jam stays a jam when the board is turned. So the orientations of up to three pieces can be
brought into one of a few standard forms.
-/
namespace Jam

/-- The placement after a quarter turn of the whole board. -/
def rot (p q b : Int) (P : Place Int) : Place Int :=
  ((P.1 + 1) % 4, p + q + b - P.2.2 - ht (· + ·) p q b P.1, P.2.1)

/-- A bar after a quarter turn of the whole board, whose last coordinate is `N`. -/
def rotBar (N : Int) (c : Bar Int) : Bar Int := (N - c.2.2.2, N - c.2.2.1, c.1, c.2.1)

theorem lt4 {r : Nat} (h : r < 4) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega

theorem barsAt_rot (p q b : Int) (P : Place Int) (h : P.1 < 4) :
    barsAt (· + ·) 0 p q b (rot p q b P) =
      (barsAt (· + ·) 0 p q b P).map (rotBar (p + q + b)) := by
  obtain ⟨r, x, y⟩ := P
  rcases lt4 h with h | h | h | h <;> dsimp only at h <;> subst h <;>
    simp [barsAt, bars, rot, rotBar, shift, ht] <;> omega

theorem hit_rot (N : Int) (c d : Bar Int) : hit (rotBar N c) (rotBar N d) ↔ hit c d := by
  simp only [hit, rotBar]; omega

theorem hits_rot {p q b : Int} {P Q : Place Int} (hP : P.1 < 4) (hQ : Q.1 < 4) :
    Hits p q b (rot p q b P) (rot p q b Q) ↔ Hits p q b P Q := by
  unfold Hits
  rw [barsAt_rot p q b P hP, barsAt_rot p q b Q hQ]
  constructor
  · rintro ⟨c, hc, d, hd, h⟩
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hc
    obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hd
    exact ⟨c, hc', d, hd', (hit_rot _ c d).1 h⟩
  · rintro ⟨c, hc, d, hd, h⟩
    exact ⟨_, List.mem_map.2 ⟨c, hc, rfl⟩, _, List.mem_map.2 ⟨d, hd, rfl⟩, (hit_rot _ c d).2 h⟩

theorem fits_rot {p q b : Int} {P : Place Int} (h : P.1 < 4) :
    Fits p q b (rot p q b P) ↔ Fits p q b P := by
  obtain ⟨r, x, y⟩ := P
  rcases lt4 h with h | h | h | h <;> dsimp only at h <;> subst h <;>
    simp [Fits, rot, wd, ht] <;> omega

/-- Every placement is the turned copy of another one. -/
theorem rot_onto (p q b : Int) (Q : Place Int) (h : Q.1 < 4) :
    ∃ P : Place Int, P.1 < 4 ∧ rot p q b P = Q := by
  obtain ⟨r, x, y⟩ := Q
  refine ⟨((r + 3) % 4, y, p + q + b - x - ht (· + ·) p q b ((r + 3) % 4)),
    Nat.mod_lt _ (by decide), ?_⟩
  rcases lt4 h with h | h | h | h <;> dsimp only at h <;> subst h <;>
    simp [rot, ht] <;> omega

theorem Good.rot {p q b : Int} {L : List (Place Int)} (h : Good p q b L) :
    Good p q b (L.map (rot p q b)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨P, hP', rfl⟩ := List.mem_map.1 hP
    exact ⟨Nat.mod_lt _ (by decide), (fits_rot (h1 P hP').1).2 (h1 P hP').2⟩
  · refine List.pairwise_map.2 (h2.imp_of_mem ?_)
    intro P Q hP hQ hn hh
    exact hn ((hits_rot (h1 P hP).1 (h1 Q hQ).1).1 hh)
  · intro Q hQ hf
    obtain ⟨Q, hQ', rfl⟩ := rot_onto p q b Q hQ
    obtain ⟨P, hP, hh⟩ := h3 Q hQ' ((fits_rot hQ').1 hf)
    exact ⟨_, List.mem_map.2 ⟨P, hP, rfl⟩, (hits_rot (h1 P hP).1 hQ').2 hh⟩

theorem Good.turn {p q b : Int} (j : Nat) {L : List (Place Int)} (h : Good p q b L) :
    ∃ M, Good p q b M ∧ M.map (·.1) = L.map (fun P => (P.1 + j) % 4) := by
  induction j with
  | zero =>
    refine ⟨L, h, List.map_congr_left fun P hP => ?_⟩
    have := (h.1 P hP).1
    omega
  | succ j ih =>
    obtain ⟨M, hM, e⟩ := ih
    refine ⟨_, hM.rot, ?_⟩
    have : (M.map (Jam.rot p q b)).map (·.1) = (M.map (·.1)).map (fun r => (r + 1) % 4) := by
      rw [List.map_map, List.map_map]; rfl
    rw [this, e, List.map_map]
    apply List.map_congr_left
    intro P _
    simp only [Function.comp]
    omega

/-- By orientation, and by column for equal orientations. -/
def Before (P Q : Place Int) : Prop := P.1 < Q.1 ∨ (P.1 = Q.1 ∧ P.2.1 ≤ Q.2.1)

instance (P Q : Place Int) : Decidable (Before P Q) := by unfold Before; infer_instance

theorem Good.sortedBefore {p q b : Int} {L : List (Place Int)} (h : Good p q b L) :
    ∃ M, Good p q b M ∧ M.Perm L ∧ M.Pairwise Before := by
  have hp := List.mergeSort_perm L (fun P Q => decide (Before P Q))
  refine ⟨_, h.perm hp.symm, hp, ?_⟩
  have := List.pairwise_mergeSort (le := fun P Q : Place Int => decide (Before P Q))
    (by intro a b c h1 h2; simp only [decide_eq_true_eq, Before] at *; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq, Before]; omega) L
  exact this.imp (by intro a b h; simpa using h)

theorem canon1 : ∀ r0 < 4, ∃ j < 4, ∀ a < 4, [a].Perm [(r0 + j) % 4] → a = 0 := by
  decide +kernel

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 4000000 in
theorem canon2 : ∀ r0 < 4, ∀ r1 < 4, ∃ j < 4, ∀ a < 4, ∀ b < 4, a ≤ b →
    [a, b].Perm [(r0 + j) % 4, (r1 + j) % 4] → a = 0 ∧ b ≤ 2 := by
  decide +kernel

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 4000000 in
theorem canon3 : ∀ r0 < 4, ∀ r1 < 4, ∀ r2 < 4, ∃ j < 4, ∀ a < 4, ∀ b < 4, ∀ c < 4, a ≤ b → b ≤ c →
    [a, b, c].Perm [(r0 + j) % 4, (r1 + j) % 4, (r2 + j) % 4] →
      a = 0 ∧ ((b = 0 ∧ c ≤ 3) ∨ (b = 1 ∧ c = 2)) := by
  decide +kernel

theorem Good.std1 {p q b : Int} {P : Place Int} (h : Good p q b [P]) :
    ∃ x y, Good p q b [(0, x, y)] := by
  obtain ⟨j, -, hj⟩ := canon1 P.1 (h.1 P (by simp)).1
  obtain ⟨M, hM, e⟩ := h.turn j
  match M, hM, e with
  | [(r, x, y)], hM, e =>
    have := hj r (hM.1 (r, x, y) (by simp)).1 (.of_eq e)
    subst this; exact ⟨x, y, hM⟩

theorem Good.std2 {p q b : Int} {P Q : Place Int} (h : Good p q b [P, Q]) :
    ∃ r x y x' y', r ≤ 2 ∧ Good p q b [(0, x, y), (r, x', y')] ∧ (r = 0 → x ≤ x') := by
  obtain ⟨j, -, hj⟩ := canon2 P.1 (h.1 P (by simp)).1 Q.1 (h.1 Q (by simp)).1
  obtain ⟨M, hM, e⟩ := h.turn j
  obtain ⟨N, hN, hp, hs⟩ := hM.sortedBefore
  have hp := hp.map (·.1)
  rw [e] at hp
  have hl := hp.length_eq
  match N, hN, hp, hs, hl with
  | [(r, x, y), (r', x', y')], hN, hp, hs, _ =>
    simp [Before] at hs
    obtain ⟨h0, h2⟩ := hj r (hN.1 (r, x, y) (by simp)).1 r' (hN.1 (r', x', y') (by simp)).1
      (by omega) hp
    subst h0
    exact ⟨r', x, y, x', y', h2, hN, by omega⟩

theorem Good.std3 {p q b : Int} {P Q R : Place Int} (h : Good p q b [P, Q, R]) :
    ∃ r s x y x' y' x'' y'', ((r = 0 ∧ s ≤ 3) ∨ (r = 1 ∧ s = 2)) ∧
      Good p q b [(0, x, y), (r, x', y'), (s, x'', y'')] ∧ (r = 0 → x ≤ x') ∧
      (r = s → x' ≤ x'') := by
  obtain ⟨j, -, hj⟩ := canon3 P.1 (h.1 P (by simp)).1 Q.1 (h.1 Q (by simp)).1 R.1 (h.1 R (by simp)).1
  obtain ⟨M, hM, e⟩ := h.turn j
  obtain ⟨N, hN, hp, hs⟩ := hM.sortedBefore
  have hp := hp.map (·.1)
  rw [e] at hp
  have hl := hp.length_eq
  match N, hN, hp, hs, hl with
  | [(r, x, y), (r', x', y'), (r'', x'', y'')], hN, hp, hs, _ =>
    simp [Before] at hs
    obtain ⟨h0, h2⟩ := hj r (hN.1 (r, x, y) (by simp)).1 r' (hN.1 (r', x', y') (by simp)).1
      r'' (hN.1 (r'', x'', y'') (by simp)).1 (by omega) (by omega) hp
    subst h0
    exact ⟨r', r'', x, y, x', y', x'', y'', h2, hN, by omega, by omega⟩

end Jam
