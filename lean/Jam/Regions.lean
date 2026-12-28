import Jam.Lower
/-! # Variables, and the ranges of `(a, b)` in which the formulas say "more pieces are needed" -/
namespace Jam

/-- The variables are `1, a, b, x0, y0, x1, y1, x2, y2`. -/
def vA : Form := [0, 1]
def vB : Form := [0, 0, 1]
def pL : Form := []
def pT : Form := vA
def at0 (r : Nat) : Place Form := (r, [0, 0, 0, 1], [0, 0, 0, 0, 1])
def at1 (r : Nat) : Place Form := (r, [0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1])
def at2 (r : Nat) : Place Form := (r, [0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1])

/-- `1 ≤ a ≤ b`. -/
def regL1 : List Clause := [[[[-1, 1]]], [[[0, -1, 1]]]]
/-- also `b ≥ a + 2` and not `(a, b) = (1, 3)`. -/
def regL2 : List Clause :=
  [[[[-1, 1]]], [[[0, -1, 1]]], [[[-2, -1, 1]]], [[[-2, 1]], [[2, 0, -1]], [[-4, 0, 1]]]]
/-- also `b ≥ 2 a + 3` and not `(a, b) = (1, 5)`. -/
def regL3 : List Clause :=
  [[[[-1, 1]]], [[[0, -1, 1]]], [[[-3, -2, 1]]], [[[-2, 1]], [[4, 0, -1]], [[-6, 0, 1]]]]
/-- `1 ≤ a` and `1 ≤ b`. -/
def regT1 : List Clause := [[[[-1, 1]]], [[[-1, 0, 1]]]]
/-- also none of the two ranges in which two pieces are enough. -/
def regT2 : List Clause :=
  [[[[-1, 1]]], [[[-1, 0, 1]]], [[[-2, 2, -3]], [[-2, -2, 1]]], [[[0, 3, -1]], [[-2, -4, 1]]]]
/-- also `a ≥ 2 b + 2` or `b ≥ 6 a + 3`. -/
def regT3 : List Clause := [[[[-1, 1]]], [[[-1, 0, 1]]], [[[-2, 1, -2]], [[-3, -6, 1]]]]

end Jam
