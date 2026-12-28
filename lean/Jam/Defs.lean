/-!
# Jamming a square board with L pieces and T pieces: definitions

Only core Lean is used, no Mathlib. A set of cells is a predicate on two whole numbers.
-/
namespace Jam

/-- A set of cells of the square grid. -/
abbrev Cells := Int → Int → Prop

/-- The L piece with arms of `a + 1` and `b + 1` cells that share the corner cell `(0, 0)`. -/
def lPiece (a b : Nat) : Cells := fun x y => (0 ≤ x ∧ x ≤ a ∧ y = 0) ∨ (x = 0 ∧ 0 ≤ y ∧ y ≤ b)

/-- The T piece: a bar of `2 a + 1` cells and `b` more cells below its middle cell. -/
def tPiece (a b : Nat) : Cells := fun x y => (0 ≤ x ∧ x ≤ 2 * a ∧ y = 0) ∨ (x = a ∧ 0 ≤ y ∧ y ≤ b)

/-- A quarter turn: the cell `(p, q)` goes to `(-q, p)`. -/
def turn (S : Cells) : Cells := fun x y => S y (-x)

/-- A shift by `(u, v)`. -/
def move (S : Cells) (u v : Int) : Cells := fun x y => S (x - u) (y - v)

/-- `P` is a copy of `S`: turned by 0, 1, 2 or 3 quarter turns and shifted. Never flipped. -/
def IsCopy (S P : Cells) : Prop :=
  ∃ u v, P = move S u v ∨ P = move (turn S) u v ∨ P = move (turn (turn S)) u v ∨
    P = move (turn (turn (turn S))) u v

/-- All cells of `P` lie on the `n` by `n` board with coordinates `0, ..., n - 1`. -/
def OnBoard (n : Nat) (P : Cells) : Prop := ∀ x y, P x y → 0 ≤ x ∧ x < n ∧ 0 ≤ y ∧ y < n

/-- `P` and `Q` have a cell in common. -/
def Meet (P Q : Cells) : Prop := ∃ x y, P x y ∧ Q x y

/-- The pieces in `L` jam the `n` by `n` board: they are copies of `S` on the board, no two of them
share a cell, and every copy of `S` on the board shares a cell with one of them. -/
def Jams (n : Nat) (S : Cells) (L : List Cells) : Prop :=
  (∀ P ∈ L, IsCopy S P ∧ OnBoard n P) ∧ L.Pairwise (fun P Q => ¬ Meet P Q) ∧
    ∀ Q, IsCopy S Q → OnBoard n Q → ∃ P ∈ L, Meet P Q

/-- `k` is the smallest number of copies of `S` that jam the `n` by `n` board. -/
def IsJamNumber (n : Nat) (S : Cells) (k : Nat) : Prop :=
  (∃ L, Jams n S L ∧ L.length = k) ∧ ∀ L, Jams n S L → k ≤ L.length

/-- The formula for L pieces. -/
def lNumber (a b : Nat) : Nat :=
  if (a = 1 ∧ b = 3) ∨ b ≤ a + 1 then 2
  else if (a = 1 ∧ b = 5) ∨ b ≤ 2 * a + 2 then 3
  else 4

/-- The formula for T pieces. -/
def tNumber (a b : Nat) : Nat :=
  if (2 * a ≤ 3 * b + 1 ∧ b ≤ 2 * a + 1) ∨ (3 * a + 1 ≤ b ∧ b ≤ 4 * a + 1) then 2
  else if a > 2 * b + 1 ∨ b > 6 * a + 2 then 4
  else 3

end Jam
