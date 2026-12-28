# The Lean proof

Lean 4.37.1 checks both theorems. No other library is needed, not even Mathlib.

The two statements are in [`Jam.lean`](Jam.lean):

- `l_pieces`: for 1 ≤ a ≤ b, the smallest number of L pieces that jam the board of side a + b + 1 is `lNumber a b`.
- `t_pieces`: for a, b ≥ 1, the smallest number of T pieces that jam the board of side 2a + b + 1 is `tNumber a b`.

What a person still has to check is that these statements say what we mean. All definitions they use are in [`Jam/Defs.lean`](Jam/Defs.lean), which is short.

## Run it

Install [Lean](https://lean-lang.org/), open a terminal in this folder and run

    lake build

This takes about 5 minutes on 4 cores. Some files need several GB of memory; with less than 16 GB, it may help to close other programs. At the end `lake build` prints what the theorems rely on. It should list only Lean's three standard axioms: `propext`, `Classical.choice`, `Quot.sound`.

| File | Content |
|---|---|
| `Jam/Defs.lean` | definitions and the two formulas |
| `Jam/Check.lean` | a small program that checks a tree of cases, and the proof that it is right |
| `Jam/Geo.lean` | bars, rectangles, and the conditions of PROOF.md as linear forms |
| `Jam/Lower.lean`, `Jam/Regions.lean` | from an accepted tree to "these copies do not jam the board" |
| `Jam/NoL.lean`, `Jam/NoT.lean` | all orientations together |
| `Jam/UpperBase.lean`, `Jam/Upper.lean` | the layouts |
| `Jam/Cells.lean` | from sets of cells to orientation and coordinates |
| `Jam/MainL.lean`, `Jam/MainT.lean` | the two theorems |
| `Jam/Cert/` | the trees, as lists of large numbers, written by a program |

The files in `Jam/Cert/` do not have to be trusted or read. If a number in them were wrong, Lean would reject the proof.
