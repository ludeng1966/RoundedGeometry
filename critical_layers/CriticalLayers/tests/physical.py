"""Independent exact physical evaluator, fixture validation and scalar cells.

Rank = sign times the unsigned binary32 magnitude bits.  No host floating
operation participates in the decision.  struct is a redundant dyadic check.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
from functools import cache
from pathlib import Path
import struct

A, M, Y = -(2**26 + 32), 3 * 2**24, 2**25
CX, CY = A + M, A + Y
FMT = (24, -126, 127)
HALF = F(1, 2)
FLOOR_THRESHOLD = F(5, 2)
CROSS = ((0, 2), (0, 3), (1, 2), (1, 3))
FIVE = ((0, 1), (0, 2))
SQUARE = ((0, 1), (0, 3), (1, 2), (2, 3))


@cache
def pow2(e):
    return F(2) ** e


@cache
def decode(r):
    exponent, fraction = divmod(abs(r), 1 << 23)
    assert exponent < 255, r
    m = fraction + ((1 << 23) if exponent else 0)
    return (-1 if r < 0 else 1) * m * pow2(max(1, exponent) - 150)


@cache
def rank(x):
    x = F(x)
    if not x:
        return 0
    t = abs(x)
    e = t.numerator.bit_length() - t.denominator.bit_length()
    if t < pow2(e):
        e -= 1
    e = max(e, -126)
    scaled = t / pow2(e - 23)
    m, rem = divmod(scaled.numerator, scaled.denominator)
    twice = rem * 2
    m += int(twice > scaled.denominator or
             (twice == scaled.denominator and m % 2 == 1))
    r = (e + 126) * (1 << 23) + m
    assert 0 <= r < 0x7f800000, (x, r)
    r = -r if x < 0 else r
    # Every value tested here is exactly representable as binary64.
    if F(float(x)) == x:
        raw = struct.unpack(">I", struct.pack(">f", float(x)))[0]
        assert r == (-1 if raw >> 31 else 1) * (raw & 0x7fffffff), (x, r, raw)
    return r


def band(x, y):
    lo, hi = rank(x), rank(y)
    assert lo <= hi and decode(lo) == x and decode(hi) == y
    return lo, hi


LOW, HIGH, XANY = band(CX-16, CX+4), band(CX+12, CX+32), band(CX-16, CX+32)
YANY, PLUS, MINUS = band(CY-8, CY+16), band(CY-4, CY), band(CY, CY)
ROOF = band(CY-8, CY+4)
EVEN, ODD = band(CX, CX), band(CX+20, CX+20)


def passes(y, interval):
    return interval[0] <= y <= interval[1]


@dataclass(frozen=True)
class Case:
    n: int
    edges: tuple
    mask: int
    inside: bool = False
    flags: tuple = ()

    @property
    def live(self):
        return frozenset(edge for k, edge in enumerate(self.edges) if self.mask >> k & 1)

    @property
    def ports(self):
        if self.flags:
            return ("R",)
        return tuple("E" if edge in self.live else "O" for edge in self.edges) if self.inside else ("Y",)

    @property
    def axes(self):
        return ("A",) + ("X",) * self.n + self.ports

    @property
    def rho(self):
        return F(2) if self.inside else FLOOR_THRESHOLD

    @property
    def base(self):
        return tuple(AXES[a][0] for a in self.axes)

    def absolute(self, x):
        assert len(x) == len(self.axes)
        return tuple(t + s for s, t in zip(self.base, x))

    def pin(self, i):
        return (0,) + tuple(16 * (k == i) for k in range(self.n)) + (
            (0,) * len(self.ports) if self.inside else (6,))

    def bounds(self, arg):
        return self.absolute(tuple(AXES[a][arg] for a in self.axes))

    def words(self):
        w = []
        def emit(i, j, ports):
            w.append(tuple(HIGH if k == i else XANY if k == j else LOW
                           for k in range(self.n)) + tuple(ports))
        for i in range(self.n):
            room = XANY if self.inside else (ROOF if self.flags and not self.flags[i] else YANY)
            emit(i, i, [room] * len(self.ports))
        for k, (a, b) in enumerate(self.edges):
            for i, j in ((a, b), (b, a)):
                if self.inside:
                    for test in (EVEN, ODD):
                        emit(i, j, [test if e == k else XANY for e in range(len(self.edges))])
                else:
                    emit(i, j, [PLUS if (a, b) in self.live else MINUS])
        return tuple(w)


AXES = {"A": (A, -3, 3), "X": (M, -8, 24), "Y": (Y-3, 0, 12), "R": (Y-3, 0, 9),
        "E": (M, -8, 8), "O": (M+20, -8, 8)}


def eval_point(case, x, words=None):
    z = case.absolute(x)
    ins = tuple(map(rank, z))
    sums = tuple(decode(ins[0]) + decode(i) for i in ins[1:])
    outs = tuple(map(rank, sums))
    allowed = all(AXES[a][1] <= t <= AXES[a][2] for a, t in zip(case.axes, x))
    words = case.words() if words is None else words
    ids = [i for i, w in enumerate(words)
           if allowed and all(passes(v, g) for v, g in zip(outs, w))]
    return {"local": list(map(str, x)), "absolute": list(map(str, z)),
            "input_ranks": list(ins), "input_values": [str(decode(i)) for i in ins],
            "exact_sums": list(map(str, sums)), "output_ranks": list(outs),
            "output_values": [str(decode(i)) for i in outs], "passing_word_indices": ids}


def elementary(splits):
    """Even indices are singleton points, odd indices are open intervals."""
    s = sorted(set(map(F, splits)))
    return tuple(pair for i, a in enumerate(s)
                 for pair in ([(a, a)] + ([(a, s[i+1])] if i+1 < len(s) else [])))


def meets(atom, lo, hi):
    a, b = atom
    return lo <= a <= hi if a == b else a < hi and lo < b


def mid(atom):
    return (atom[0] + atom[1]) / 2


@cache
def raw(axis):
    """Split at every midpoint of adjacent input floats, including ties."""
    base, lo, hi = AXES[axis]
    cuts = {F(lo), F(hi)}
    for r in range(rank(base+lo)-1, rank(base+hi)+1):
        t = (decode(r) + decode(r+1))/2 - base
        if lo <= t <= hi:
            cuts.add(t)
            assert rank(base+t) == r + (r & 1)
    out = []
    for atom in elementary(cuts):
        t = mid(atom)
        i = rank(base+t)
        v = decode(i)
        # Distances to both neighbouring floats certify a nearest rank.
        assert abs(base+t-v) <= min(abs(base+t-decode(i-1)), abs(base+t-decode(i+1)))
        if axis == "A":
            assert v == A
            j = None
        else:
            j = rank(decode(rank(A)) + v)
            if axis == "X":
                assert passes(j, XANY)
                assert passes(j, LOW) == (t < 6)
                assert passes(j, HIGH) == (t > 10)
            elif axis in ("Y", "R"):
                assert passes(j, ROOF) == (t < 9)
                assert passes(j, YANY)
                assert passes(j, PLUS) == (t <= 5)
                assert passes(j, MINUS) == (0 < t <= 5)
            else:
                assert passes(j, XANY)
                assert passes(j, EVEN) == (axis == "E" and -2 <= t <= 2)
                assert passes(j, ODD) == (axis == "O" and -2 < t < 2)
        out.append((atom, i, j))
    return tuple(out)


@cache
def scalar(axis, radius, track='closed'):
    """Closed perturbation windows over a true physical input cell partition.
    Cuts are shifted only when the vector of pass bits can change.  Raw
    atoms with equal truth need not be adjacent to be pooled as outcomes.
    """
    _, lo, hi = AXES[axis]
    lo, hi = lo + radius, hi - radius
    assert track in ("closed", "strict", "limit")
    if lo > hi or (lo == hi and track == "strict"):
        return (), (), ()
    tests = {"A": (), "X": (LOW, HIGH, XANY), "Y": (YANY, PLUS, MINUS),
             "R": (YANY, PLUS, MINUS, ROOF), "E": (XANY, EVEN, ODD), "O": (XANY, EVEN, ODD)}[axis]
    cells = tuple((a, frozenset(g for g in tests if passes(j, g))) for a, _, j in raw(axis))
    walls = {a[1] for (a, f), (b, g) in zip(cells, cells[1:]) if f != g}
    cuts = {lo, hi} | {x+s for x in walls for s in (-radius, radius) if lo <= x+s <= hi}
    atoms = elementary(cuts)
    types = tuple(dict.fromkeys(f for a, f in cells))
    images = []
    for c in atoms:
        x = mid(c)
        # At strict centres, the closed window must miss the closure
        # of every failing product cell. At positive limit radii use
        # an open window on each axis. Limit(0) follows the library.
        if track == "strict":
            if x == lo or x == hi:
                images.append((-1,))  # touches the exterior of the input box
                continue
            image = {types.index(f) for (a,b), f in cells if a <= x+radius and x-radius <= b}
        elif track == "limit" and radius > 0:
            image = {types.index(f) for (a,b), f in cells if a < x+radius and x-radius < b}
        else:
            image = {types.index(f) for a, f in cells if meets(a, x-radius, x+radius)}
        assert image
        images.append(tuple(sorted(image)))
    return atoms, types, tuple(images)


def parse_ints(line):
    return tuple(int(v) for v in line.split(","))


def read_lean(path):
    cases = {}
    packed = {}
    rec = None
    for line in Path(path).read_text(encoding="utf-8-sig").splitlines():
        tag, *s = line.split("\t")
        if tag == "P":
            name, d, size, lo, hi = s
            assert name not in cases
            rec = cases[name] = dict(d=int(d), size=int(size), lo=parse_ints(lo), hi=parse_ints(hi),
                                     words=[], pins=[])
        elif tag == "F":
            assert list(map(parse_ints, s)) == [FMT] * rec["d"]
            assert "input" not in rec
            rec["input"] = True
        elif tag == "W":
            word = []
            assert len(s) == rec["d"] - 1
            for k, token in enumerate(s, 1):
                a, b, lo, hi, *fmt = parse_ints(token)
                assert a == 0 and b == k and tuple(fmt) == FMT and lo <= hi
                word.append((lo, hi))
            rec["words"].append(tuple(word))
        elif tag == "Q":
            rec["pins"].append(parse_ints(s[0]))
        elif tag == "C":
            key, positions = map(parse_ints, s)
            assert key not in packed
            packed[key] = positions
        else:
            raise ValueError(line)
    return cases, packed


def roof_case(mask):
    """Two labels in positions 0 and 4, capacities 2 and 1, two flag values."""
    deck = list(range(6))
    goal = (mask & 1, (2 if mask & 4 else 4) + ((mask >> 1) & 1))
    for source, target in reversed(tuple(zip((0, 4), goal))):
        j = deck.index(target)
        deck[source], deck[j] = deck[j], deck[source]
    groups = [int(v >= 4) for v in deck]
    flags = tuple(v % 2 == 1 for v in deck)
    edges = tuple(combinations(range(6), 2))
    live = sum((groups[i] == groups[j]) << k for k,(i,j) in enumerate(edges))
    assert flags[0] == bool(mask & 1) and flags[4] == bool(mask & 2)
    assert (groups[0] == groups[4]) == bool(mask & 4)
    return Case(6, edges, live, flags=flags)


def fixtures(path):
    cases, packed = read_lean(path)
    specs = {"six-together": Case(4, CROSS, 5), "six-separate": Case(4, CROSS, 9),
             "nine-together": Case(4, CROSS, 5, True), "nine-separate": Case(4, CROSS, 9, True),
             "five-together": Case(3, FIVE, 2), "five-separate": Case(3, FIVE, 1),
             "triangle": Case(3, ((0,1), (0,2), (1,2)), 7),
             "ring-isolate": Case(5, SQUARE, 15)}
    for k in range(16):
        specs[f"floor-{k}"] = Case(4, CROSS, k)
        specs[f"phase-{k}"] = Case(4, CROSS, k, True)
    for k in range(8):
        specs[f"roof-{k}"] = roof_case(k)
    assert set(specs) == set(cases)
    for name, case in specs.items():
        m = cases[name]
        assert m["input"] and m["d"] == len(case.axes)
        assert (m["lo"], m["hi"]) == (case.bounds(1), case.bounds(2))
        assert m["size"] == len(m["words"]) and Counter(m["words"]) == Counter(case.words()), name
        idx = (0, 2, 1) if name.startswith("five") else (
            (0, 1) if name.startswith(("six", "nine")) else range(case.n))
        if case.flags:
            idx = (0, 4)
        assert m["pins"] == [case.absolute(case.pin(i)) for i in idx]
    assert len({tuple(cases[f"phase-{k}"]["words"]) for k in range(16)}) == 1
    summary = dict(programs=len(specs), words=sum(m["size"] for m in cases.values()),
                   gates=sum(m["size"]*(m["d"]-1) for m in cases.values()),
                   pins=sum(len(m["pins"]) for m in cases.values()), assignments=len(packed))
    return cases, specs, packed, summary
