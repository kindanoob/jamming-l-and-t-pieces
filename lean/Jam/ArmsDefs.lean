import Jam.Defs
/-!
# T pieces with arms of different lengths (Question 4.5): definitions
-/
namespace Jam

/-- The piece with arms of `p` and `q` cells: a bar of `p + q + 1` cells and `b` more cells below
the cell in column `p`. For `p = 0` it is an L piece, for `p = q` a T piece. -/
def armsPiece (p q b : Nat) : Cells :=
  fun x y => (0 ≤ x ∧ x ≤ p + q ∧ y = 0) ∨ (x = p ∧ 0 ≤ y ∧ y ≤ b)

/-- The sizes for which two pieces are enough. -/
def ArmsTwo (p q b : Nat) : Prop :=
  (q ≤ b ∧ b + p ≤ 2 * q + 1 ∧ b ≤ 3 * p + 1) ∨
  (q ≤ p + 1 ∧ q ≤ b + 1 ∧ b ≤ 2 * p + 1) ∨
  (p + q ≤ 2 * b + 1 ∧ b ≤ 2 * p + 1 ∧ b ≤ q + 3) ∨
  (b = q ∧ b ≤ 4 * p + 1) ∨
  (p + q ≤ b + 1 ∧ 2 * b + p ≤ 2 * q + 2) ∨
  b = p + q + 1 ∨
  (b ≤ p ∧ p + q ≤ 3 * b + 1) ∨
  (2 * p + q + 1 ≤ b ∧ b ≤ 3 * p + q + 1) ∨
  (q = 1 ∧ b ≤ 2 * p + 3)

/-- The sizes for which three pieces are enough (they may include some for which two are). -/
def ArmsThree (p q b : Nat) : Prop :=
  (p + q ≤ 2 * b + 2 ∧ b ≤ 4 * p + 2 * q + 2) ∨
  (b ≤ p ∧ p + q ≤ 4 * b + 2) ∨
  (b ≤ 2 * p ∧ p + q ≤ 3 * b + 2) ∨
  (b = 2 * p + 1 ∧ q ≤ 5 * p + 4) ∨
  (p = 1 ∧ q ≤ b ∧ b ≤ 3 * q + 4) ∨
  (p = 0 ∧ q = 1 ∧ b = 5) ∨
  (p = 0 ∧ q = 5 ∧ b = 1)

instance (p q b : Nat) : Decidable (ArmsTwo p q b) := by unfold ArmsTwo; infer_instance
instance (p q b : Nat) : Decidable (ArmsThree p q b) := by unfold ArmsThree; infer_instance

/-- The formula for `p ≤ q`. -/
def armsNumber (p q b : Nat) : Nat :=
  if ArmsTwo p q b then 2 else if ArmsThree p q b then 3 else 4

end Jam
