# How few L or T pieces jam a square board?

[![DOI](https://zenodo.org/badge/github/1515722657.svg)](https://doi.org/10.5281/zenodo.25730665)

Put copies of one piece on a square board until no further copy fits. How few copies can be enough?

![An L piece where 3 copies are needed, a T piece where 3 are needed, and a T piece with a longer stem where 2 are enough](example.svg)

The pieces may be turned but not flipped. The side of the board equals the number of cells of the piece. Emma Miller, Mitchel O'Connor and Nathan Shank studied this in [*Clumsy Packing of Polyominoes in Finite Space*](https://arxiv.org/abs/2203.06675) (published in the [PUMP Journal, 2024](https://doi.org/10.46787/pump.v7i0.3638)). They proved that L pieces need between 2 and 5 copies and T pieces between 2 and 4, and asked in Questions 4.3 and 4.4 when each number occurs. Here is the complete answer.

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

**[Read the proof: PROOF.md](PROOF.md)**

## What has been checked, and what has not

- **Both answers are proved in Lean 4**, a program that checks proofs. The Lean proof assumes nothing beyond Lean's three standard axioms and uses no other library. It is in the folder [`lean`](lean).
- The proof that fewer copies are not enough was found by computer and is too long to read. PROOF.md explains why it is a proof. The layouts can be checked by hand.
- `check.py` tests the layouts from the definition on all boards up to side 40, and tries everything on boards up to side 13. A faster program, `programs/search.cpp`, tried everything for all L pieces with b ≤ 24 and all T pieces with a, b ≤ 18. All results agree with the tables.
- **No mathematician has reviewed this work yet.**
- Searches on 28 December 2026 found no earlier answer to the two questions. If you know one, please open an issue and I will correct this page.

## How AI was used

This work was developed under my direction with extensive assistance from Claude (Anthropic) and OpenAI Codex.

- **OpenAI Codex:** choosing the two questions, exploring formulas from computed values, finding all the layouts, and the idea of describing free places by rectangles.
- **Claude:** proving both formulas for all sizes, drafting the written proof, the Lean code, the Python and C++ programs, and drafting the texts.
- **Me:** I set the goal of finding open questions with exact answers, had Codex search for them, and had Claude check what Codex found.

I reviewed the formal problem statement, the code and the text, and I take full responsibility for this repository. The two tables above are checked mechanically: `lake build` checks the Lean proof of both for every size, and `check.py` tests the layouts and searches small boards completely. These programs do not check the wording of the texts or whether the answer is new.

## Related work

Google DeepMind has published [Lean proofs of the theorems in the paper](https://github.com/google-deepmind/formal-papers-2022/tree/main/arxiv/2203.06675). They do not cover the questions answered here, and nothing from them is used.

## Check it yourself

You need Python 3.8 or newer and nothing else:

```
python check.py
```

It takes a few seconds and ends with `ALL CHECKS PASSED`. To see a layout:

```
python check.py L 3 6
python check.py T 3 10
```

To check the Lean proof, see [`lean/README.md`](lean/README.md).

## Files

| File | What it is |
|---|---|
| `PROOF.md` | The theorems, the layouts and the proof |
| `check.py` | Tests and drawings |
| `lean/` | The proof in Lean 4 |
| `programs/search.cpp` | The faster search |
| `programs/lb.py`, `ub.py`, `second_solver.py` | An independent proof with the solvers z3 and cvc5 |
| `programs/certificates/` | The programs that produced the certificates in `lean/Jam/Cert` |
| `example.svg` | The picture above |
| `LICENSE` | Apache 2.0 |

Author: Evgenii Pavlov
