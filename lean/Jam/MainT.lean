import Jam.Upper
import Jam.NoT
/-! # The theorem for T pieces -/
namespace Jam

/-- Fewer pieces than the formula says cannot jam the board. -/
theorem lower_T (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) (M : List (Place Int)) (h : Good a a b M) :
    tNumber a b ≤ M.length := by
  obtain ⟨M, h, hM, hs⟩ := h.sorted
  rw [← hM]
  match M, h, hs with
  | [], h, _ => exact absurd h (not_good_nil (by omega) (by omega) (by omega))
  | [(r0, x0, y0)], h, hs =>
    exfalso
    obtain ⟨pts, hc⟩ := noT1 r0 (h.1 (r0, x0, y0) (by simp)).1
    refine hc.sound [a, b, x0, y0, 0, 0, 0, 0] ?_ ?_
    · simp [regT1, Holds, AllNonneg, ev]; omega
    · simpa [pT, vA, vB, at0, evPlace, ev] using h
  | [(r0, x0, y0), (r1, x1, y1)], h, hs =>
    simp only [List.length_cons, List.length_nil]
    refine Classical.byContradiction fun hn => ?_
    simp at hs
    obtain ⟨pts, hc⟩ := noT2 r0 r1 (by omega) (h.1 (r1, x1, y1) (by simp)).1
    refine hc.sound [a, b, x0, y0, x1, y1, 0, 0] ?_ ?_
    · unfold tNumber at hn
      simp [regT2, Holds, AllNonneg, ev]; split at hn <;> omega
    · simpa [pT, vA, vB, at0, at1, evPlace, ev] using h
  | [(r0, x0, y0), (r1, x1, y1), (r2, x2, y2)], h, hs =>
    simp only [List.length_cons, List.length_nil]
    refine Classical.byContradiction fun hn => ?_
    simp at hs
    obtain ⟨pts, hc⟩ := noT3 r0 r1 r2 (by omega) (by omega) (h.1 (r2, x2, y2) (by simp)).1
    refine hc.sound [a, b, x0, y0, x1, y1, x2, y2] ?_ ?_
    · unfold tNumber at hn
      simp [regT3, Holds, AllNonneg, ev]; split at hn <;> (try split at hn) <;> omega
    · simpa [pT, vA, vB, at0, at1, at2, evPlace, ev] using h
  | _ :: _ :: _ :: _ :: M, _, _ =>
    simp only [List.length_cons]
    unfold tNumber; split <;> (try split) <;> omega

/-- As many pieces as the formula says are enough. -/
theorem upper_T (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ M : List (Place Int), Good a a b M ∧ M.length = tNumber a b := by
  by_cases h1 : a > 2 * b + 1
  · exact ⟨_, goodT_wide4 a b (by omega) (by omega), by
      unfold tNumber; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl⟩
  by_cases h2 : b > 6 * a + 2
  · exact ⟨_, goodT_tall4 a b (by omega) (by omega), by
      unfold tNumber; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl⟩
  by_cases h3 : a = b
  · exact ⟨_, goodT_eq a b (by omega) (by omega) (by omega), by
      unfold tNumber; rw [ite_eq_left (by omega)]; rfl⟩
  by_cases h4 : b < a ∧ 2 * a ≤ 3 * b + 1
  · exact ⟨_, goodT_wide2 a b (by omega) (by omega) (by omega), by
      unfold tNumber; rw [ite_eq_left (by omega)]; rfl⟩
  by_cases h5 : a < b ∧ b < 2 * a
  · exact ⟨_, goodT_mid2 a b (by omega) (by omega) (by omega), by
      unfold tNumber; rw [ite_eq_left (by omega)]; rfl⟩
  by_cases h6 : 2 * a ≤ b ∧ b ≤ 2 * a + 1
  · exact ⟨_, goodT_double2 a b (by omega) (by omega) (by omega), by
      unfold tNumber; rw [ite_eq_left (by omega)]; rfl⟩
  by_cases h7 : 3 * a + 1 ≤ b ∧ b ≤ 4 * a + 1
  · exact ⟨_, goodT_tall2 a b (by omega) (by omega) (by omega), by
      unfold tNumber; rw [ite_eq_left (by omega)]; rfl⟩
  by_cases h8 : a = 2 * b + 1
  · exact ⟨_, goodT_wide3x a b (by omega) (by omega) (by omega), by
      unfold tNumber; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl⟩
  by_cases h9 : b < a
  · exact ⟨_, goodT_wide3 a b (by omega) (by omega) (by omega), by
      unfold tNumber; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl⟩
  by_cases h10 : b ≤ 3 * a
  · exact ⟨_, goodT_mid3 a b (by omega) (by omega) (by omega), by
      unfold tNumber; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl⟩
  · exact ⟨_, goodT_tall3 a b (b / 2) (by omega) (by omega) (by omega) (by omega) (by omega), by
      unfold tNumber; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl⟩

/-- **T pieces.** For `a, b ≥ 1`, the smallest number of T pieces with a bar of `2 a + 1` cells and a
stem of `b` cells that jam the board of side `2 a + b + 1` is `tNumber a b`. -/
theorem jam_T (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsJamNumber (2 * a + b + 1) (tPiece a b) (tNumber a b) := by
  rw [tPiece_eq]
  exact isJamNumber_of (by omega) (by omega) (by omega) (by omega) (upper_T a b ha hb)
    (lower_T a b ha hb)

end Jam
