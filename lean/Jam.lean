import Jam.MainL
import Jam.MainT

/-!
# Jamming a square board with L pieces and T pieces

The definitions are in `Jam/Defs.lean`. `IsJamNumber n S k` says that `k` is the smallest number of
copies of `S`, turned but not flipped, that jam the board of side `n`.
-/

/-- **L pieces** (Question 4.3 of Miller, O'Connor and Shank). -/
theorem l_pieces (a b : Nat) (ha : 1 ≤ a) (hab : a ≤ b) :
    Jam.IsJamNumber (a + b + 1) (Jam.lPiece a b) (Jam.lNumber a b) := Jam.jam_L a b ha hab

/-- **T pieces** (Question 4.4 of Miller, O'Connor and Shank). -/
theorem t_pieces (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Jam.IsJamNumber (2 * a + b + 1) (Jam.tPiece a b) (Jam.tNumber a b) := Jam.jam_T a b ha hb

#print axioms l_pieces
#print axioms t_pieces
