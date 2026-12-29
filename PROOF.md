# Proof

Columns and rows are numbered from 0, rows from top to bottom. [X] is 1 if X is true and 0 otherwise.

**Theorem 1 (L pieces).** For 1 ≤ a ≤ b, the smallest number of copies that jam the board of side a + b + 1 is

2 + [b ≥ a + 2] + [b ≥ 2a + 3] − [(a, b) = (1, 3) or (1, 5)].

**Theorem 2 (T pieces).** For a, b ≥ 1, the smallest number of copies that jam the board of side 2a + b + 1 is

- 2 if 2a ≤ 3b + 1 and b ≤ 2a + 1, or if 3a + 1 ≤ b ≤ 4a + 1,
- 4 if a ≥ 2b + 2 or b ≥ 6a + 3,
- 3 otherwise.

## 1. Free places are what rectangles leave over

Both pieces consist of two straight bars that share a cell. Describe a copy by its orientation r (0, 1, 2 or 3 clockwise quarter turns) and by the smallest column x and smallest row y of its cells. In orientation 0 the L has its corner cell at the top left and the longer arm pointing down, and the T has its bar at the top.

For a fixed orientation, the copies that fit on the board are given by 0 ≤ x ≤ X and 0 ≤ y ≤ Y, where X and Y depend on a and b only.

Two bars share a cell exactly when their column ranges overlap and their row ranges overlap. So the places (x, y) at which a new copy hits a given one form at most four rectangles, one for each pair of bars. Hence:

> The board is jammed exactly when, for each of the four orientations, these rectangles cover all places with 0 ≤ x ≤ X, 0 ≤ y ≤ Y.

All limits of these rectangles are sums of a, b and the coordinates of the copies on the board, with whole-number factors.

## 2. The stated number is enough

Each layout lists its copies as (r, x, y).

**L pieces**

| Case | Copies |
|---|---|
| b = a | (0, a−1, 0), (0, a, a) |
| b = a + 1 | (0, 0, a), (0, b, a) |
| (1, 3) | (0, 1, 0), (2, 2, 1) |
| (1, 5) | (0, 0, 0), (1, 1, 2), (3, 1, 4) |
| a + 2 ≤ b ≤ 2a + 1 | (0, b−a−2, 0), (0, b−a−1, a), (0, b, a) |
| b = 2a + 2 | (0, a−1, 0), (3, a, b), (1, a, a+1) |
| b ≥ 2a + 3 | (0, a−1, a), (1, 0, a−1), (2, b−a+1, 0), (3, a, b−a+1) |

**T pieces**

| Case | Copies |
|---|---|
| a ≥ 2b + 2 | (0, 0, b−1), (1, 2a+1−b, 0), (2, b, 2a+1−b), (3, b−1, b) |
| b ≥ 6a + 3 | (0, 0, a−1), (1, a+1, 0), (2, b, a+1), (3, a−1, b) |
| a = b | (0, 0, a−1), (0, b, 2a) |
| b < a, 2a ≤ 3b + 1 | (0, 0, b), (2, b, 2a−b) |
| a < b < 2a | (0, b−a, a−1), (2, a, a) |
| 2a ≤ b ≤ 2a + 1 | (0, a, a−1), (1, a, b) |
| 3a + 1 ≤ b ≤ 4a + 1 | (0, a, 2a), (2, b−a, 0) |
| a = 2b + 1 | (0, 0, b), (0, 0, 2a), (2, b, 2b+1) |
| b < a ≤ 2b, 2a ≥ 3b + 2 | (0, 0, 2a−3b−2), (0, b, 2a−2b−1), (2, 0, 2a−b) |
| 2a + 2 ≤ b ≤ 3a | (0, 0, 0), (0, a+1, 2a), (2, 2a+2, 0) |
| 4a + 2 ≤ b ≤ 6a + 2 | (0, a, 2a), (0, b−a, 2a), (2, ⌊b/2⌋, 0) |

The sizes (1, 3) and (1, 5) also satisfy the conditions of a later row, but their own rows need one copy less. By Section 1 it has to be shown that the copies fit, that they share no cell, and that the rectangles cover everything. Each is a statement about linear inequalities in a, b, x and y (and ⌊b/2⌋ in the last row). The Lean proof checks them for all a and b at once.

## 3. Fewer are not enough

Suppose the formula says "more than k", with k = 1, 2 or 3, and that k copies jam the board. (An empty board is never jammed.) Fix their orientations. The order of the copies does not matter, so there are 4, 10 and 20 cases for k = 1, 2, 3, for each of the two pieces.

In one case the unknowns are a, b and the coordinates of the copies, at most eight whole numbers. We know:

- the inequalities for a and b from the formula,
- each copy fits on the board,
- no two copies share a cell: for each pair of bars, one of the four inequalities "left of", "right of", "above", "below" holds,
- for every orientation and every pair of numbers (x, y): either this place is not on the board (one of four inequalities), or one of the at most 4k rectangles contains it (four inequalities at once).

The last item may be used for any (x, y), in particular for coordinates such as x = x₁ + a + 1 that depend on the unknowns. Each choice gives an "or" of linear conditions. Finitely many of these conditions already contradict each other. The proof is a tree: each node picks one of the "or" conditions and has one branch for each of its alternatives. At the end of each branch, some of the inequalities collected on the way are multiplied by positive whole numbers and added up, and the result is "a negative number is at least 0".

The trees for all cases together have about 355,000 nodes. They were found with the solver z3. How they were found does not matter for the proof, because Lean goes through every tree and checks each sum. Since a and b stay unknown, one tree covers all sizes of the board.

**Why a finite tree was to be expected.** Suppose some place (x, y) is not covered, and take one with the smallest x + y. Then x is 0 or (x − 1, y) is covered, so x is 0 or one more than the right end of a rectangle. In the same way y is 0 or one more than the lower end of a rectangle. So only finitely many places need to be looked at, and their coordinates are linear in the unknowns.

## 4. Arms of different lengths

Now the bar has p cells on the left and q cells on the right of the cell with the stem, and the stem has b cells. The board has side p + q + b + 1. The case p = q = 0 is a straight bar and is left out.

**Theorem 3.** Let p ≤ q, q ≥ 1 and b ≥ 1. The smallest number of copies that jam the board is the one in the third table of README.md. For p > q, exchange p and q.

The last sentence holds because a reflection of the board turns every jam into a jam of the piece with exchanged arms.

**The stated number is enough.** The file `arms_layouts.json` lists 76 zones. A zone is a set of sizes given by linear inequalities, for example "b ≤ 2p + 1 and b ≥ q". Each zone has a layout whose positions are linear in p, q and b. Section 1 holds for these pieces too, so "this layout jams the board everywhere in this zone" is again a statement about linear inequalities. Two things are shown with trees as in Section 3: every zone does what it says, and every size lies in a zone with the right number of copies. In three of these trees a node may also split into the two cases f < 0 and f ≥ 0, for a linear expression f.

**Fewer are not enough.** This works as in Section 3, now with p, q and b as unknown numbers. Two steps make it shorter:

- *Turning the board.* If the board is turned by a quarter turn, a jam stays a jam and every orientation goes up by 1 (3 becomes 0). For up to three copies this leaves the orientations 0; 00, 01, 02; 000, 001, 002, 003 and 012.
- *Sorting.* Copies with the same orientation may be listed so that their columns never decrease.

So there are 9 cases. Their trees have about 289,000 nodes together. Lean needs less memory if long trees are cut into parts, so the certificates consist of up to 169 smaller pieces for each case.

## 5. If flipping is allowed

For L pieces and for T pieces with equal arms, computations suggest one difference: the two exceptions for L pieces disappear, so the number is 2 + [b ≥ a + 2] + [b ≥ 2a + 3]. The solvers z3 and cvc5 confirm for all sizes that fewer copies are not enough, and z3 confirms the layouts (`programs/lb.py M ...`, `programs/ub.py`, `programs/second_solver.py`). This is not proved in Lean. T pieces with equal arms look the same after a flip, so nothing changes for them.

For 0 < p < q, flipping changes the number for some sizes, in both directions: for (p, q, b) = (1, 2, 3) it goes from 2 to 3, and for (2, 10, 3) from 4 to 3. This was found by trying everything on these boards. We have no formula for this case.
