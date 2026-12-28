"""An independent proof of the answer for unequal arms with the solvers z3 and cvc5.
Needs: pip install z3-solver cvc5. Run: python solvers.py     (about 3 minutes on 4 cores)

Unknown whole numbers: the sizes p, q, b and the coordinates of the copies. A form is a tuple of
coefficients of (1, p, q, b, x0, y0, x1, y1, ...); "at least 0" is meant."""
import json, os, sys
from concurrent.futures import ProcessPoolExecutor
import cvc5
from z3 import And, IntVal, Ints, Int, Not, Or, Solver, SolverFor, sat

p, q, b = SIZES = Ints("p q b")
DOMAIN = [p >= 0, q >= p, q >= 1, b >= 1]
TWO = Or(And(q <= b, b + p <= 2*q + 1, b <= 3*p + 1), And(q <= p + 1, q <= b + 1, b <= 2*p + 1),
         And(p + q <= 2*b + 1, b <= 2*p + 1, b <= q + 3), And(b == q, b <= 4*p + 1),
         And(p + q <= b + 1, 2*b + p <= 2*q + 2), b == p + q + 1, And(b <= p, p + q <= 3*b + 1),
         And(2*p + q + 1 <= b, b <= 3*p + q + 1), And(q == 1, b <= 2*p + 3))
THREE = Or(And(p + q <= 2*b + 2, b <= 4*p + 2*q + 2), And(b <= p, p + q <= 4*b + 2),
           And(b <= 2*p, p + q <= 3*b + 2), And(b == 2*p + 1, q <= 5*p + 4),
           And(p == 1, q <= b, b <= 3*q + 4), And(p == 0, q == 1, b == 5), And(p == 0, q == 5, b == 1))


def clauses(turns):
    """What must hold if copies with these orientations jam the board: 'or' conditions, each a list
    of alternatives, each a list of forms. First the basic ones, then one for each candidate place."""
    n = 4 + 2 * len(turns)
    unit = lambda i: tuple(int(j == i) for j in range(n))
    add = lambda f, g: tuple(x + y for x, y in zip(f, g))
    sub = lambda f, g: tuple(x - y for x, y in zip(f, g))
    one, P, Q, B = map(unit, range(4))
    Z = (0,) * n; W = add(P, Q); N = add(W, B)
    less = lambda f, g: sub(sub(g, f), one)
    bars = [[(Z, W, Z, Z), (P, P, Z, B)], [(B, B, Z, W), (Z, B, P, P)],
            [(Z, W, B, B), (Q, Q, Z, B)], [(Z, Z, Z, W), (Z, B, Q, Q)]]
    size = lambda r: (W, B) if r % 2 == 0 else (B, W)
    basic, groups = [], []
    for i, r in enumerate(turns):
        x, y = unit(4 + 2 * i), unit(5 + 2 * i); w, h = size(r)
        basic.append([[x, y, sub(N, add(x, w)), sub(N, add(y, h))]])
        here = [(add(x, s[0]), add(x, s[1]), add(y, s[2]), add(y, s[3])) for s in bars[r]]
        basic += [[[less(c[1], d[0])], [less(d[1], c[0])], [less(c[3], d[2])], [less(d[3], c[2])]]
                  for old in groups for c in old for d in here]
        groups.append(here)
    used, places = [c for g in groups for c in g], []
    for r in range(4):
        w, h = size(r)
        xs = dict.fromkeys([Z] + [add(sub(c[1], s[0]), one) for c in used for s in bars[r]])
        ys = dict.fromkeys([Z] + [add(sub(c[3], s[2]), one) for c in used for s in bars[r]])
        for x in xs:
            for y in ys:
                places.append([[less(x, Z)], [less(N, add(x, w))], [less(y, Z)], [less(N, add(y, h))]] +
                    [[sub(add(x, s[1]), c[0]), sub(c[1], add(x, s[0])), sub(add(y, s[3]), c[2]),
                      sub(c[3], add(y, s[2]))] for c in used for s in bars[r]])
    return basic, places


def expr(f, v):
    e = IntVal(f[0])
    for c, x in zip(f[1:], v):
        if c: e = e + c * x
    return e >= 0


def either(c, v): return Or([And([expr(f, v) for f in alt]) for alt in c])


def both(conditions):
    """What the two solvers say."""
    s = Solver(); s.add(*conditions)
    text = "(set-logic QF_LIA)\n" + "\n".join(l for l in s.sexpr().splitlines() if not l.startswith(";"))
    tm = cvc5.TermManager(); c = cvc5.Solver(tm); names = cvc5.SymbolManager(tm)
    parser = cvc5.InputParser(c, names)
    parser.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6, text + "\n(check-sat)", "x")
    out = ""
    while True:
        command = parser.nextCommand()
        if command.isNull(): break
        out += str(command.invoke(c, names))
    return str(s.check()), out.strip()


def fewer(turns):
    """No jam with these orientations where the formula says that more copies are needed."""
    k = len(turns); v = list(SIZES) + [Int(f"c{i}") for i in range(2 * k)]
    basic, places = clauses(turns)
    known = DOMAIN + [either(c, v) for c in basic] + ([Not(TWO)] if k >= 2 else []) + ([Not(THREE)] if k >= 3 else [])
    s = SolverFor("QF_LIA"); s.add(known); chosen = set()
    while s.check() == sat:
        m = s.model(); val = [1] + [m.eval(x, model_completion=True).as_long() for x in v]
        true = lambda f: sum(x * y for x, y in zip(f, val)) >= 0
        i = next((i for i, c in enumerate(places) if i not in chosen and not any(all(map(true, a)) for a in c)), None)
        if i is None: return f"JAM {turns} {val}", False
        chosen.add(i); s.add(either(places[i], v))
    r = both(known + [either(places[i], v) for i in chosen])
    return f"{k} copies, orientations {turns}: z3 {r[0]}, cvc5 {r[1]}", r == ("unsat", "unsat")


def enough(job):
    """In this zone the layout jams the board."""
    k, i, entry = job; turns = [c[0] for c in entry["copies"]]
    pos = [f for c in entry["copies"] for f in c[1:]]; basic, places = clauses(turns)
    put = lambda f: tuple(f[j] + sum(f[4 + m] * g[j] for m, g in enumerate(pos)) for j in range(4))
    wrong = Or([Not(either([[put(f) for f in alt] for alt in c], SIZES)) for c in basic + places])
    r = both(DOMAIN + [expr(f, SIZES) for f in entry["zone"]] + [wrong])
    return f"layout {i} with {k} copies: z3 {r[0]}, cvc5 {r[1]}", r == ("unsat", "unsat")


if __name__ == "__main__":
    here = os.path.dirname(os.path.abspath(__file__))
    data = json.load(open(os.path.join(here, "..", "..", "arms_layouts.json")))
    good = True
    for k, region in (("2", TWO), ("3", And(THREE, Not(TWO))), ("4", And(Not(THREE), Not(TWO)))):
        r = both(DOMAIN + [region] + [Or([Not(expr(f, SIZES)) for f in e["zone"]]) for e in data[k]])
        print(f"zones for {k} copies cover all sizes: z3 {r[0]}, cvc5 {r[1]}", flush=True)
        good = good and r == ("unsat", "unsat")
    # turning the board turns all copies, so these orientations are enough
    cases = [(0,), (0, 0), (0, 1), (0, 2), (0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 2)]
    with ProcessPoolExecutor(4) as pool:
        for part in (pool.map(fewer, cases), pool.map(enough, [(k, i, e) for k in data for i, e in enumerate(data[k])])):
            for text, ok in part:
                good = good and ok; print(text, flush=True)
    print("ALL CONFIRMED" if good else "SOMETHING IS WRONG"); sys.exit(0 if good else 1)
