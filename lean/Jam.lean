import Jam.MainL
import Jam.MainT
import Jam.MainArms

/-!
# Jamming a square board with L pieces and T pieces

The definitions are in `Jam/Defs.lean` and `Jam/ArmsDefs.lean`. `IsJamNumber n S k` says that `k` is the smallest number of
copies of `S`, turned but not flipped, that jam the board of side `n`.
-/

/-- **L pieces** (Question 4.3 of Miller, O'Connor and Shank). -/
theorem l_pieces (a b : Nat) (ha : 1 ≤ a) (hab : a ≤ b) :
    Jam.IsJamNumber (a + b + 1) (Jam.lPiece a b) (Jam.lNumber a b) := Jam.jam_L a b ha hab

/-- **T pieces** (Question 4.4 of Miller, O'Connor and Shank). -/
theorem t_pieces (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Jam.IsJamNumber (2 * a + b + 1) (Jam.tPiece a b) (Jam.tNumber a b) := Jam.jam_T a b ha hb

/-- **T pieces with arms of different lengths** (Question 4.5, pieces may be turned). The arms have
`p` and `q` cells, in any order, and the stem has `b` cells. For `p = 0` it is an L piece. -/
theorem arms_pieces (p q b : Nat) (hpq : 1 ≤ p + q) (hb : 1 ≤ b) :
    Jam.IsJamNumber (p + q + b + 1) (Jam.armsPiece p q b)
      (Jam.armsNumber (min p q) (max p q) b) := Jam.jam_arms p q b hpq hb

#print axioms l_pieces
#print axioms t_pieces
#print axioms arms_pieces
