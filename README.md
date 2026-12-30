# How few L or T pieces jam a square board?

[![DOI](https://zenodo.org/badge/github/1515722657.svg)](https://doi.org/10.5281/zenodo.25730665)

Put copies of one piece on a square board until no further copy fits. How few copies can be enough?

![An L piece where 3 copies are needed, a T piece where 3 are needed, and a T piece with a longer stem where 2 are enough](example.svg)

The pieces may be turned but not flipped. The side of the board equals the number of cells of the piece. Emma Miller, Mitchel O'Connor and Nathan Shank studied this in [*Clumsy Packing of Polyominoes in Finite Space*](https://arxiv.org/abs/2203.06675) (published in the [PUMP Journal, 2024](https://doi.org/10.46787/pump.v7i0.3638)). They proved that L pieces need between 2 and 5 copies and T pieces between 2 and 4, and asked in Questions 4.3 and 4.4 of the arXiv version when each number occurs. (The published version does not contain the questions.) Here is the complete answer. Question 4.5 asks the same for T pieces with arms of different lengths, and the answer to that is below too.

**L pieces.** The arms have a + 1 and b + 1 cells and share the corner cell, with 1 ≤ a ≤ b. The board has side a + b + 1.

| Smallest number | When |
|---|---|
| 2 | b ≤ a + 1, and also (a, b) = (1, 3) |
| 3 | a + 2 ≤ b ≤ 2a + 2 except (1, 3), and also (a, b) = (1, 5) |
| 4 | b ≥ 2a + 3 except (1, 5) |

Five copies are never needed. The paper expected 3 for (3, 6) and 4 for (2, 7), and both are right.

**T pieces.** The bar has 2a + 1 cells, and b more cells hang below its middle cell, with a, b ≥ 1. The board has side 2a + b + 1.

| Smallest number | When |
|---|---|
| 2 | 2a ≤ 3b + 1 and b ≤ 2a + 1, or 3a + 1 ≤ b ≤ 4a + 1 |
| 4 | a ≥ 2b + 2 or b ≥ 6a + 3 |
| 3 | all other cases |

The two separate ranges for 2 are a surprise: for a = 3, the stems b = 7, 8, 10 need 2, 3 and 2 copies.

**T pieces with arms of different lengths.** The bar has p cells to the left and q cells to the right of the cell that carries the stem, and the stem has b cells. The board has side p + q + b + 1. A reflection of the board exchanges the arms, so let p ≤ q. For p = 0 this is an L piece, for p = q the T piece from above. The number is again 2, 3 or 4.

| Smallest number | When at least one of these holds |
|---|---|
| 2 | q ≤ b, b ≤ 2q + 1 − p and b ≤ 3p + 1 |
| | q ≤ p + 1, q ≤ b + 1 and b ≤ 2p + 1 |
| | p + q ≤ 2b + 1, b ≤ 2p + 1 and b ≤ q + 3 |
| | b = q and b ≤ 4p + 1 |
| | p + q ≤ b + 1 and 2b ≤ 2q + 2 − p |
| | b = p + q + 1 |
| | b ≤ p and p + q ≤ 3b + 1 |
| | 2p + q + 1 ≤ b ≤ 3p + q + 1 |
| | q = 1 and b ≤ 2p + 3 |
| 3, if not 2 | p + q ≤ 2b + 2 and b ≤ 4p + 2q + 2 |
| | b ≤ p and p + q ≤ 4b + 2 |
| | b ≤ 2p and p + q ≤ 3b + 2 |
| | b = 2p + 1 and q ≤ 5p + 4 |
| | p = 1 and q ≤ b ≤ 3q + 4 |
| | (p, q, b) = (0, 1, 5) or (0, 5, 1) |
| 4 | all other cases |

The question also asks about pieces that may not be turned. That part is not answered here. For p = q the paper has exact formulas (Theorems 3.14 and 3.15). For arms of different lengths we have no formula. The number then has no upper limit: it grows when the stem gets longer and the arms stay the same. The reason is that a copy blocks only positions at most p + q columns to its left or right, and there are b + 1 columns to choose from, so at least (b + 1) / (2p + 2q + 1) copies are needed.

**[Read the proof: PROOF.md](PROOF.md)**

## What has been checked, and what has not

- **All three answers are proved in Lean 4**, a program that checks proofs. The Lean proof assumes nothing beyond Lean's three standard axioms and uses no other library. It is in the folder [`lean`](lean).
- The proof that fewer copies are not enough was found by computer and is too long to read. PROOF.md explains why it is a proof. The layouts can be checked by hand.
- `check.py` tests the layouts from the definition on all boards up to side 40, and tries everything on boards up to side 13. A faster program, `programs/search.cpp`, tried everything for all L pieces with b ≤ 24 and all T pieces with a, b ≤ 18. `check_arms.py` tests the layouts for arms of different lengths, for all 1,703 sizes with p + q + b ≤ 26, and tries everything for the 150 sizes with p + q + b ≤ 11. `programs/arms/search.cpp` tried everything for the 925 sizes with p + q + b ≤ 21. All results agree with the tables.
- **No mathematician has reviewed this work yet.**
- Searches on 28 December 2026 found no earlier answer to the three questions. If you know one, please open an issue and I will correct this page.

## How AI was used

This work was developed under my direction with extensive assistance from Claude (Anthropic) and OpenAI Codex.

- **OpenAI Codex:** choosing the first two questions, exploring formulas for them from computed values, finding their layouts, and the idea of describing free places by rectangles.
- **Claude:** finding the formula and the layouts for arms of different lengths, proving all formulas for all sizes, drafting the written proof, the Lean code, the Python and C++ programs, and drafting the texts.
- **A review of version 1.1:** Claude, in a separate session, reviewed the whole repository. Version 1.1.1 corrects the mistakes it found in the texts and in one search program; the three tables did not change.
- **Me:** I set the goal of finding open questions with exact answers, had Codex search for them, and had Claude check what Codex found.

I read the formal problem statement and the written proof, ran `check.py` and `check_arms.py` and looked through the code. I did not verify every step of the proof myself. I take full responsibility for this repository. The three tables above are checked mechanically: `lake build` checks the Lean proof of all of them for every size, and `check.py` and `check_arms.py` test the layouts and search small boards completely. These programs do not check the wording of the texts or whether the answer is new.

## Related work

Google DeepMind has published [Lean proofs of the theorems in the paper](https://github.com/google-deepmind/formal-papers-2022/tree/main/arxiv/2203.06675). They do not cover the questions answered here, and nothing from them is used. They also show that Conjecture 4.2 of the paper, on L pieces that may not be turned, is false as printed.

Question 4.1 is about rectangles. [`proof-clumsy-rectangle-packing`](https://github.com/discrete-proof-notes/proof-clumsy-rectangle-packing) claims that six 3 × 6 rectangles are the smallest number on the 18 × 18 board. We have not checked this claim.

## Check it yourself

You need Python 3.8 or newer and nothing else:

```
python check.py
python check_arms.py
```

Each takes a few seconds and ends with `ALL CHECKS PASSED`. To see a layout:

```
python check.py L 3 6
python check.py T 3 10
python check_arms.py 1 4 6
```

To check the Lean proof, see [`lean/README.md`](lean/README.md).

## Files

| File | What it is |
|---|---|
| `PROOF.md` | The theorems, the layouts and the proof |
| `check.py` | Tests and drawings for L and T pieces |
| `check_arms.py`, `arms_layouts.json` | The same for arms of different lengths, and the layouts |
| `lean/` | The proof in Lean 4 |
| `programs/search.cpp` | The faster search |
| `programs/lb.py`, `ub.py`, `second_solver.py` | A second proof with solvers: z3 for the layouts, z3 and cvc5 for "fewer are not enough" |
| `programs/certificates/` | The programs that produced the certificates in `lean/Jam/Cert` |
| `programs/arms/` | For arms of different lengths: the search, an independent proof with z3 and cvc5 (`solvers.py`), and the programs that produced the certificates |
| `example.svg` | The picture above |
| `LICENSE` | Apache 2.0 |

Author: Evgenii Pavlov
