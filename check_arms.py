"""T pieces with arms of p and q cells and a stem of b cells: formula, layouts and a test.

    python check_arms.py            test all sizes with p + q + b <= 26 and search small boards
    python check_arms.py 1 4 6      draw a layout for p = 1, q = 4, b = 6

p <= q, q >= 1, b >= 1, board side p+q+b+1. For p = 0 it is an L piece, for p = q the T piece.
Pieces may be turned, not flipped. The layouts are in arms_layouts.json: each entry has a zone (forms
c0 + c1 p + c2 q + c3 b that are at least 0 there) and copies (turns, column, row), where column and
row are such forms too. Needs Python 3.8 or newer, nothing else.
"""
import json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(HERE, "arms_layouts.json")) as f:
    LAYOUTS = json.load(f)


def number(p, q, b):
    """The formula."""
    two = [q <= b <= min(2 * q + 1 - p, 3 * p + 1),
           q <= p + 1 and q <= b + 1 and b <= 2 * p + 1,
           p + q <= 2 * b + 1 and b <= min(2 * p + 1, q + 3),
           b == q and b <= 4 * p + 1,
           p + q <= b + 1 and 2 * b <= 2 * q + 2 - p,
           b == p + q + 1,
           b <= p and p + q <= 3 * b + 1,
           2 * p + q + 1 <= b <= 3 * p + q + 1,
           q == 1 and b <= 2 * p + 3]
    three = [p + q <= 2 * b + 2 and b <= 4 * p + 2 * q + 2,
             b <= p and p + q <= 4 * b + 2,
             b <= 2 * p and p + q <= 3 * b + 2,
             b == 2 * p + 1 and q <= 5 * p + 4,
             p == 1 and q <= b <= 3 * q + 4,
             (p, q, b) in ((0, 1, 5), (0, 5, 1))]
    return 2 if any(two) else 3 if any(three) else 4


def piece(p, q, b, turns):
    """Cells (column, row) after some quarter turns, smallest column and row 0."""
    cells = [(x, 0) for x in range(p + q + 1)] + [(p, y) for y in range(1, b + 1)]
    for _ in range(turns):
        cells = [(-y, x) for x, y in cells]
    dx, dy = min(x for x, y in cells), min(y for x, y in cells)
    return [(x - dx, y - dy) for x, y in cells]


def layouts(p, q, b):
    """All listed layouts for this size."""
    value = lambda form: sum(c * v for c, v in zip(form, (1, p, q, b)))
    for entry in LAYOUTS[str(number(p, q, b))]:
        if all(value(form) >= 0 for form in entry["zone"]):
            yield [(r, value(x), value(y)) for r, x, y in entry["copies"]]


def places(p, q, b):
    """Every way to put one piece on the board, as sets of cells."""
    n = p + q + b + 1
    for turns in range(4):
        cells = piece(p, q, b, turns)
        w, h = max(x for x, y in cells), max(y for x, y in cells)
        for y in range(n - h):
            for x in range(n - w):
                yield frozenset((x + i, y + j) for i, j in cells)


def jams(p, q, b, copies):
    """Test from the definition: on the board, no overlap, no free place left."""
    n, used = p + q + b + 1, set()
    for turns, x, y in copies:
        for i, j in piece(p, q, b, turns):
            c = (x + i, y + j)
            if c in used or not (0 <= c[0] < n and 0 <= c[1] < n):
                return False
            used.add(c)
    return not any(used.isdisjoint(s) for s in places(p, q, b))


def search(p, q, b):
    """The smallest number of pieces, by trying everything."""
    allp = list(places(p, q, b))
    meet = [sum(1 << j for j, t in enumerate(allp) if s & t) for s in allp]

    def possible(free, k):
        if not free: return True
        if not k: return False
        options = free & meet[(free & -free).bit_length() - 1]
        while options:
            j = (options & -options).bit_length() - 1
            options &= options - 1
            if possible(free & ~meet[j], k - 1): return True
        return False
    k = 1
    while not possible((1 << len(allp)) - 1, k): k += 1
    return k


def draw(p, q, b):
    n, copies = p + q + b + 1, next(layouts(p, q, b))
    board = [["."] * n for _ in range(n)]
    for name, (turns, x, y) in zip("ABCD", copies):
        for i, j in piece(p, q, b, turns): board[y + j][x + i] = name
    print("\n".join(" ".join(row) for row in board))
    print(f"{number(p, q, b)} pieces, jammed: {jams(p, q, b, copies)}")


def main():
    if len(sys.argv) == 4:
        p, q, b = map(int, sys.argv[1:])
        if not (0 <= p <= q and q >= 1 and b >= 1):
            sys.exit("needed: 0 <= p <= q, q >= 1, b >= 1")
        return draw(p, q, b)
    if len(sys.argv) != 1:
        sys.exit(__doc__)
    sizes = [(p, q, b) for p in range(26) for q in range(max(p, 1), 26) for b in range(1, 26)
             if p + q + b <= 26]
    bad = []
    for s in sizes:
        found = list(layouts(*s))
        # at least one layout; all of them jam the board; one copy less must be noticed
        if not found or not all(len(c) == number(*s) and jams(*s, c) and not jams(*s, c[1:])
                                for c in found):
            bad.append(s)
    small = [s for s in sizes if sum(s) <= 11]
    wrong = [s for s in small if search(*s) != number(*s)]
    print(f"{len(sizes)} sizes tested, {len(bad)} without a correct layout; "
          f"{len(small)} boards searched, {len(wrong)} differ from the formula")
    print("ALL CHECKS PASSED" if not bad and not wrong else "SOMETHING IS WRONG")
    sys.exit(0 if not bad and not wrong else 1)


if __name__ == "__main__":
    main()
