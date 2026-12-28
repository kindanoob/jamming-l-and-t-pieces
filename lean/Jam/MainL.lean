import Jam.Upper
import Jam.NoL
/-! # The theorem for L pieces -/
namespace Jam

/-- Fewer pieces than the formula says cannot jam the board. -/
theorem lower_L (a b : Nat) (ha : 1 ≤ a) (hab : a ≤ b) (M : List (Place Int)) (h : Good 0 a b M) :
    lNumber a b ≤ M.length := by
  obtain ⟨M, h, hM, hs⟩ := h.sorted
  rw [← hM]
  match M, h, hs with
  | [], h, _ => exact absurd h (not_good_nil (by omega) (by omega) (by omega))
  | [(r0, x0, y0)], h, hs =>
    exfalso
    obtain ⟨pts, hc⟩ := noL1 r0 (h.1 (r0, x0, y0) (by simp)).1
    refine hc.sound [a, b, x0, y0, 0, 0, 0, 0] ?_ ?_
    · simp [regL1, Holds, AllNonneg, ev]; omega
    · simpa [pL, vA, vB, at0, evPlace, ev] using h
  | [(r0, x0, y0), (r1, x1, y1)], h, hs =>
    simp only [List.length_cons, List.length_nil]
    refine Classical.byContradiction fun hn => ?_
    simp at hs
    obtain ⟨pts, hc⟩ := noL2 r0 r1 (by omega) (h.1 (r1, x1, y1) (by simp)).1
    refine hc.sound [a, b, x0, y0, x1, y1, 0, 0] ?_ ?_
    · unfold lNumber at hn
      simp [regL2, Holds, AllNonneg, ev]; split at hn <;> omega
    · simpa [pL, vA, vB, at0, at1, evPlace, ev] using h
  | [(r0, x0, y0), (r1, x1, y1), (r2, x2, y2)], h, hs =>
    simp only [List.length_cons, List.length_nil]
    refine Classical.byContradiction fun hn => ?_
    simp at hs
    obtain ⟨pts, hc⟩ := noL3 r0 r1 r2 (by omega) (by omega) (h.1 (r2, x2, y2) (by simp)).1
    refine hc.sound [a, b, x0, y0, x1, y1, x2, y2] ?_ ?_
    · unfold lNumber at hn
      simp [regL3, Holds, AllNonneg, ev]; split at hn <;> (try split at hn) <;> omega
    · simpa [pL, vA, vB, at0, at1, at2, evPlace, ev] using h
  | _ :: _ :: _ :: _ :: M, _, _ =>
    simp only [List.length_cons]
    unfold lNumber; split <;> (try split) <;> omega

/-- As many pieces as the formula says are enough. -/
theorem upper_L (a b : Nat) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∃ M : List (Place Int), Good 0 a b M ∧ M.length = lNumber a b := by
  by_cases h1 : a = b
  · exact ⟨_, goodL_eq a b (by omega) (by omega) (by omega), by unfold lNumber; simp; omega⟩
  by_cases h2 : b = a + 1
  · exact ⟨_, goodL_succ a b (by omega) (by omega) (by omega), by unfold lNumber; simp; omega⟩
  by_cases h3 : a = 1 ∧ b = 3
  · exact ⟨_, goodL_one3 a b (by omega) (by omega) (by omega) (by omega), by
      unfold lNumber; simp; omega⟩
  by_cases h4 : a = 1 ∧ b = 5
  · exact ⟨_, goodL_one5 a b (by omega) (by omega) (by omega) (by omega), by
      unfold lNumber; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl⟩
  by_cases h5 : b ≤ 2 * a + 1
  · exact ⟨_, goodL_mid a b (by omega) (by omega) (by omega), by
      unfold lNumber; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl⟩
  by_cases h6 : b = 2 * a + 2
  · exact ⟨_, goodL_edge a b (by omega) (by omega) (by omega), by
      unfold lNumber; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl⟩
  · exact ⟨_, goodL_far a b (by omega) (by omega), by
      unfold lNumber; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; rfl⟩

/-- **L pieces.** For `1 ≤ a ≤ b`, the smallest number of L pieces with arms of `a + 1` and `b + 1`
cells that jam the board of side `a + b + 1` is `lNumber a b`. -/
theorem jam_L (a b : Nat) (ha : 1 ≤ a) (hab : a ≤ b) :
    IsJamNumber (a + b + 1) (lPiece a b) (lNumber a b) := by
  rw [lPiece_eq]
  exact isJamNumber_of (by omega) (by omega) (by omega) (by omega) (upper_L a b ha hab)
    (lower_L a b ha hab)

end Jam
