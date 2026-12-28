import Jam.ArmsCover
import Jam.Mirror
import Jam.Cert.Arms12
import Jam.Cert.Arms3_000
import Jam.Cert.Arms3_001
import Jam.Cert.Arms3_002
import Jam.Cert.Arms3_003
import Jam.Cert.Arms3_012
/-! # The theorem for T pieces with arms of different lengths -/
namespace Jam

theorem armsPiece_eq (p q b : Nat) : armsPiece p q b = shape p q b := by
  funext x y; apply propext; simp only [armsPiece, shape]

section lower
variable {p q b : Nat} (hpq : p ≤ q) (hq : 1 ≤ q) (hb : 1 ≤ b)
include hpq hq hb

theorem no1 (P : Place Int) : ¬ Good p q b [P] := by
  intro h
  obtain ⟨x, y, h⟩ := h.std1
  refine noA0.sound [p, q, b, x, y] (holds_dom _ hpq hq hb) ?_
  simpa [aP, aQ, aB, aAt0, evPlace, ev] using h

theorem no2 (h2 : ¬ ArmsTwo p q b) (P Q : Place Int) : ¬ Good p q b [P, Q] := by
  intro h
  obtain ⟨r, x, y, x', y', hr, h, hx⟩ := h.std2
  have hd := holds_append (holds_dom [x, y, x', y'] hpq hq hb) (holds_outTwo _ h2 hq)
  have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases this with rfl | rfl | rfl
  · refine noA00.sound [p, q, b, x, y, x', y'] (holds_append hd ?_) ?_
    · have := hx rfl
      simp [Holds, AllNonneg, ev]; omega
    · simpa [aP, aQ, aB, aAt0, aAt1, evPlace, ev] using h
  · refine noA01.sound [p, q, b, x, y, x', y'] hd ?_
    simpa [aP, aQ, aB, aAt0, aAt1, evPlace, ev] using h
  · refine noA02.sound [p, q, b, x, y, x', y'] hd ?_
    simpa [aP, aQ, aB, aAt0, aAt1, evPlace, ev] using h

theorem no3 (h2 : ¬ ArmsTwo p q b) (h3 : ¬ ArmsThree p q b) (P Q R : Place Int) :
    ¬ Good p q b [P, Q, R] := by
  intro h
  obtain ⟨r, s, x, y, x', y', x'', y'', hr, h, hx, hx'⟩ := h.std3
  have hd := holds_append (holds_dom [x, y, x', y', x'', y''] hpq hq hb)
    (holds_append (holds_outTwo _ h2 hq) (holds_outThree _ h3 hq hb))
  have : (r = 0 ∧ s = 0) ∨ (r = 0 ∧ s = 1) ∨ (r = 0 ∧ s = 2) ∨ (r = 0 ∧ s = 3) ∨
    (r = 1 ∧ s = 2) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine noA000.sound [p, q, b, x, y, x', y', x'', y''] (holds_append hd ?_) ?_
    · have := hx rfl
      have := hx' rfl
      simp [Holds, AllNonneg, ev]; omega
    · simpa [aP, aQ, aB, aAt0, aAt1, aAt2, evPlace, ev] using h
  · refine noA001.sound [p, q, b, x, y, x', y', x'', y''] (holds_append hd ?_) ?_
    · have := hx rfl
      simp [Holds, AllNonneg, ev]; omega
    · simpa [aP, aQ, aB, aAt0, aAt1, aAt2, evPlace, ev] using h
  · refine noA002.sound [p, q, b, x, y, x', y', x'', y''] (holds_append hd ?_) ?_
    · have := hx rfl
      simp [Holds, AllNonneg, ev]; omega
    · simpa [aP, aQ, aB, aAt0, aAt1, aAt2, evPlace, ev] using h
  · refine noA003.sound [p, q, b, x, y, x', y', x'', y''] (holds_append hd ?_) ?_
    · have := hx rfl
      simp [Holds, AllNonneg, ev]; omega
    · simpa [aP, aQ, aB, aAt0, aAt1, aAt2, evPlace, ev] using h
  · refine noA012.sound [p, q, b, x, y, x', y', x'', y''] hd ?_
    simpa [aP, aQ, aB, aAt0, aAt1, aAt2, evPlace, ev] using h

/-- Fewer pieces than the formula says cannot jam the board. -/
theorem lower_arms (M : List (Place Int)) (h : Good p q b M) : armsNumber p q b ≤ M.length := by
  unfold armsNumber
  match M, h with
  | [], h => exact absurd h (not_good_nil (by omega) (by omega) (by omega))
  | [P], h => exact absurd h (no1 hpq hq hb P)
  | [P, Q], h =>
    split
    · simp
    · next h2 => exact absurd h (no2 hpq hq hb h2 P Q)
  | [P, Q, R], h =>
    split
    · simp
    · next h2 =>
      split
      · simp
      · next h3 => exact absurd h (no3 hpq hq hb h2 h3 P Q R)
  | _ :: _ :: _ :: _ :: M, _ =>
    simp only [List.length_cons]
    split <;> (try split) <;> omega
end lower

theorem use_zones {k : Nat} {region : List Clause} {Z : List Zone} (hc : Refuted' (region ++ Z.map outClause))
    (hok : ∀ z ∈ Z, ZoneOK z) (hs : Z.all (fun z => shortZone z && z.2.length == k) = true)
    (p q b : Int) (hr : ∀ c ∈ region, Holds [1, p, q, b, 0, 0] c) :
    ∃ M : List (Place Int), Good p q b M ∧ M.length = k := by
  obtain ⟨z, hz, h⟩ := pick hc _ hr
  have := List.all_eq_true.1 hs z hz
  rw [Bool.and_eq_true] at this
  exact ⟨_, (hok z hz).good this.1 p q b h, by rw [List.length_map]; exact eq_of_beq this.2⟩

/-- As many pieces as the formula says are enough. -/
theorem upper_arms {p q b : Nat} (hpq : p ≤ q) (hq : 1 ≤ q) (hb : 1 ≤ b) :
    ∃ M : List (Place Int), Good p q b M ∧ M.length = armsNumber p q b := by
  have hd := holds_dom (p := p) (q := q) (b := b) [0, 0] hpq hq hb
  unfold armsNumber
  split
  · next h2 =>
    exact use_zones cover2 zones2_ok zones2_short _ _ _ (holds_append hd (holds_inTwo _ h2))
  · next h2 =>
    split
    · next h3 =>
      refine use_zones cover3 zones3_ok zones3_short _ _ _ (holds_append hd ?_)
      intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact holds_inThree _ h3
      · exact holds_outTwo _ h2 hq c hc
    · next h3 =>
      exact use_zones cover4 zones4_ok zones4_short _ _ _
        (holds_append hd (holds_append (holds_outTwo _ h2 hq) (holds_outThree _ h3 hq hb)))

/-- The exact number for any two arms. -/
theorem jam_arms (p q b : Nat) (hpq : 1 ≤ p + q) (hb : 1 ≤ b) :
    IsJamNumber (p + q + b + 1) (armsPiece p q b) (armsNumber (min p q) (max p q) b) := by
  rw [armsPiece_eq]
  refine isJamNumber_of (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · obtain ⟨M, hM, hl⟩ := upper_arms (p := min p q) (q := max p q) (b := b) (by omega) (by omega) hb
    rcases Nat.le_total p q with h | h
    · rw [Nat.min_eq_left h, Nat.max_eq_right h] at hM hl ⊢; exact ⟨M, hM, hl⟩
    · rw [Nat.min_eq_right h, Nat.max_eq_left h] at hM hl ⊢
      exact ⟨_, hM.mir, by rw [List.length_map]; exact hl⟩
  · intro M hM
    rcases Nat.le_total p q with h | h
    · rw [Nat.min_eq_left h, Nat.max_eq_right h]; exact lower_arms h (by omega) hb M hM
    · rw [Nat.min_eq_right h, Nat.max_eq_left h]
      have := lower_arms h (by omega) hb _ hM.mir
      rwa [List.length_map] at this

end Jam
