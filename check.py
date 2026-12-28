"""Fewest L or T pieces that jam a square board: formula, layouts and a test from the definition.

    python check.py             test all boards up to side 40 (layouts) and small boards (search)
    python check.py L 3 6       draw a layout for the L piece with a = 3, b = 6
    python check.py T 3 10      draw a layout for the T piece with a = 3, b = 10

L piece: arms of a+1 and b+1 cells sharing the corner cell, 1 <= a <= b, board side a+b+1.
T piece: bar of 2a+1 cells, stem of b cells below its middle, a, b >= 1, board side 2a+b+1.
Pieces may be turned, not flipped. Needs Python 3.8 or newer, nothing else.
"""
import sys


def number(kind, a, b):
    """The formula."""
    if kind == "L":
        return 2 + (b > a + 1) + (b > 2 * a + 2) - ((a, b) in ((1, 3), (1, 5)))
    if (2 * a <= 3 * b + 1 and b <= 2 * a + 1) or 3 * a + 1 <= b <= 4 * a + 1:
        return 2
    return 4 if a > 2 * b + 1 or b > 6 * a + 2 else 3


def piece(kind, a, b, turns):
    """Cells (column, row) of the piece after some quarter turns, smallest column and row 0."""
    left, right = (0, a) if kind == "L" else (a, a)
    cells = [(x, 0) for x in range(left + right + 1)] + [(left, y) for y in range(1, b + 1)]
    for _ in range(turns):
        cells = [(-y, x) for x, y in cells]
    dx, dy = min(x for x, y in cells), min(y for x, y in cells)
    return [(x - dx, y - dy) for x, y in cells]


def layout(kind, a, b):
    """Pieces as (turns, column, row) of the smallest column and row."""
    if kind == "L":
        if a == b: return [(0, a - 1, 0), (0, a, a)]
        if b == a + 1: return [(0, 0, a), (0, b, a)]
        if (a, b) == (1, 3): return [(0, 1, 0), (2, 2, 1)]
        if (a, b) == (1, 5): return [(0, 0, 0), (1, 1, 2), (3, 1, 4)]
        if b <= 2 * a + 1: return [(0, b - a - 2, 0), (0, b - a - 1, a), (0, b, a)]
        if b == 2 * a + 2: return [(0, a - 1, 0), (3, a, b), (1, a, a + 1)]
        return [(0, a - 1, a), (1, 0, a - 1), (2, b - a + 1, 0), (3, a, b - a + 1)]
    k = number(kind, a, b)
    if k == 4:
        c = min(a, b)
        d = 2 * a + 1 - c
        return [(0, 0, c - 1), (1, d, 0), (2, b, d), (3, c - 1, b)]
    if k == 2:
        if a == b: return [(0, 0, a - 1), (0, b, 2 * a)]
        if a > b: return [(0, 0, b), (2, b, 2 * a - b)]
        if b < 2 * a: return [(0, b - a, a - 1), (2, a, a)]
        if b <= 2 * a + 1: return [(0, a, a - 1), (1, a, b)]
        return [(0, a, 2 * a), (2, b - a, 0)]
    if a == 2 * b + 1: return [(0, 0, b), (0, 0, 2 * a), (2, b, 2 * b + 1)]
    if a > b: return [(0, 0, 2 * a - 3 * b - 2), (0, b, 2 * a - 2 * b - 1), (2, 0, 2 * a - b)]
    if b <= 3 * a: return [(0, 0, 0), (0, a + 1, 2 * a), (2, 2 * a + 2, 0)]
    return [(0, a, 2 * a), (0, b - a, 2 * a), (2, b // 2, 0)]


def side(kind, a, b):
    return (a if kind == "L" else 2 * a) + b + 1


def places(kind, a, b):
    """Every way to put one piece on the board, as sets of cells."""
    n = side(kind, a, b)
    result = []
    for turns in range(4):
        cells = piece(kind, a, b, turns)
        w, h = max(x for x, y in cells), max(y for x, y in cells)
        result += [frozenset((x + i, y + j) for i, j in cells)
                   for y in range(n - h) for x in range(n - w)]
    return result


def jams(kind, a, b, pieces):
    """Test from the definition: on the board, no overlap, no free place left."""
    n = side(kind, a, b)
    used = set()
    for turns, x, y in pieces:
        for i, j in piece(kind, a, b, turns):
            c = (x + i, y + j)
            if c in used or not (0 <= c[0] < n and 0 <= c[1] < n):
                return False
            used.add(c)
    return all(used & p for p in places(kind, a, b))


def search(kind, a, b):
    """The smallest number of pieces, by trying everything."""
    allp = places(kind, a, b)
    meet = [sum(1 << j for j, q in enumerate(allp) if p & q) for p in allp]

    def possible(free, k):
        if not free: return True
        if not k: return False
        target = (free & -free).bit_length() - 1      # some piece must block this free place
        options = free & meet[target]
        while options:
            j = (options & -options).bit_length() - 1
            options &= options - 1
            if possible(free & ~meet[j], k - 1): return True
        return False
    k = 1
    while not possible((1 << len(allp)) - 1, k): k += 1
    return k


def draw(kind, a, b):
    n, pieces = side(kind, a, b), layout(kind, a, b)
    board = [["."] * n for _ in range(n)]
    for name, (turns, x, y) in zip("ABCD", pieces):
        for i, j in piece(kind, a, b, turns): board[y + j][x + i] = name
    print("\n".join(" ".join(row) for row in board))
    print(f"{number(kind, a, b)} pieces, jammed: {jams(kind, a, b, pieces)}")


def main():
    if len(sys.argv) == 4 and sys.argv[1] in ("L", "T"):
        kind, a, b = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
        if a < 1 or b < 1 or (kind == "L" and a > b):
            sys.exit("a and b must be at least 1, and a <= b for L pieces")
        return draw(kind, a, b)
    if len(sys.argv) != 1:
        sys.exit(__doc__)
    good = True
    for kind in "LT":
        sizes = [(a, b) for a in range(1, 40) for b in range(a if kind == "L" else 1, 40)
                 if side(kind, a, b) <= 40]
        bad = [s for s in sizes if len(layout(kind, *s)) != number(kind, *s)
               or not jams(kind, *s, layout(kind, *s))]
        # a layout with one piece less must be noticed
        bad += [s for s in sizes if jams(kind, *s, layout(kind, *s)[1:])]
        small = [(a, b) for a, b in sizes if side(kind, a, b) <= 13]
        wrong = [s for s in small if search(kind, *s) != number(kind, *s)]
        print(f"{kind}: {len(sizes)} layouts tested, {len(bad)} wrong; "
              f"{len(small)} boards searched, {len(wrong)} differ from the formula")
        good = good and not bad and not wrong
    print("ALL CHECKS PASSED" if good else "SOMETHING IS WRONG")
    sys.exit(0 if good else 1)


if __name__ == "__main__":
    main()
