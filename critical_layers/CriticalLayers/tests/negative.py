"""Controlled faults and exact separating witnesses, independent of the B5 oracle."""
from fractions import Fraction as F
from itertools import product
from grid import bits, grid
from physical import (A, PLUS, MINUS, AXES, FLOOR_THRESHOLD,
                      decode, rank, raw, eval_point, passes, elementary, mid)


def centre(case, i, j=None):
    out = [0] * len(case.axes)
    out[1+i] = 16
    if j is not None:
        out[1+j] = 8
    if not case.inside:
        out[-1] = FLOOR_THRESHOLD
    return tuple(out)


def factor_values(axis, centre, r):
    """All input ranks attainable in one closed window, with witnesses."""
    low, high = centre-r, centre+r
    base, a, b = AXES[axis]
    assert a <= low <= high <= b
    cuts = {low, high}
    for atom, _, _ in raw(axis):
        cuts.update(t for t in atom if low <= t <= high)
    vals = {}
    for atom in elementary(cuts):
        x = mid(atom)
        vals.setdefault(rank(base+x), x)
    return tuple(vals.items())


def first_failure(case, words, p, r, skip_last_round=False):
    """Enumerate products of actual input ranks. Return a real failed point or None."""
    r = F(r)
    axes = [factor_values(a, x, r) for a, x in zip(case.axes, p)]
    assert len(axes[0]) == 1 and decode(axes[0][0][0]) == A
    tables = []
    for k, axis in enumerate(axes[1:]):
        table = []
        for i, t in axis:
            z = A + decode(i)
            valid = bits(j for j, w in enumerate(words)
                         if (decode(w[k][0]) <= z <= decode(w[k][1]) if skip_last_round
                             else passes(rank(z), w[k])))
            table.append((t, valid))
        tables.append(table)
    for row in product(*tables):
        possible = (1 << len(words)) - 1
        for _, mask in row:
            possible &= mask
        if not possible:
            return (axes[0][0][1],) + tuple(t for t, _ in row)
    return None


def directed_fault(words, i, j, remove):
    # A directed lane is identified from its physical bands, not the word position.
    from physical import HIGH, XANY
    out = []
    count = 0
    for w in words:
        if w[i] == HIGH and w[j] == XANY:
            count += 1
            if remove:
                continue
            assert w[-1] == PLUS
            w = w[:-1] + (MINUS,)
        out.append(w)
    assert count == (2 if remove else 1)
    return tuple(out)


def mutants(cases, specs):
    results = []
    def record(name, reason, good, wg, bad, wb, p, r, fault_wins=False, omit=False):
        winner, winner_words, loser, loser_words = (bad, wb, good, wg) if fault_wins else (good, wg, bad, wb)
        assert first_failure(winner, winner_words, p, r) is None
        x = first_failure(loser, loser_words, p, r, omit)
        assert x is not None
        base = eval_point(good, x, wg)
        mutant = eval_point(bad, x, wb)
        if omit:
            mutant["output_ranks"] = None
            mutant["output_values"] = None
            mutant["passing_word_indices"] = []
        assert bool(base["passing_word_indices"]) != bool(mutant["passing_word_indices"])
        if not omit:
            a = grid(good, r, wg)["labels"]
            b = grid(bad, r, wb, check=False)["labels"]
            assert (a[0] == a[1]) != (b[0] == b[1]), name
        rec = dict(id=name, failure=reason, radius=str(r), local_centre=list(map(str, p)),
                   reference_centre=list(map(str, good.absolute(p))),
                   mutant_centre=list(map(str, bad.absolute(p))),
                   reference_cube=not fault_wins, mutant_cube=fault_wins,
                   reference_point=base, mutant_point=mutant)
        if not omit:
            rec.update(reference_components=a, mutant_components=b)
        results.append(rec)

    def design(tag):
        return specs[tag], tuple(cases[tag]["words"])
    s, ws = design("six-separate")
    t, wt = design("six-together")
    cross, wc = design("floor-11")
    q = list(centre(s, 0, 3))
    q[-1] = F(1, 4)
    record("B-R3", "omit the output rounding, compare the exact sum to singleton CY",
           s, ws, s, ws, tuple(q), 0, omit=True)
    record("B-R5a", "change only direction 0 to 2 from the closed gate to the lower-open gate",
           t, wt, t, directed_fault(wt, 0, 2, False), centre(t, 0, 2), t.rho)
    record("B-R5b", "add both directions of the cross-class edge 0 to 3",
           s, ws, cross, wc, centre(s, 0, 3), s.rho, True)
    a, wa = design("nine-separate")
    c, wphase = design("phase-11")
    assert wa == wphase
    record("B-R7a", "replace the odd physical origin by the even one on edge 0 to 3",
           a, wa, c, wphase, centre(a, 0, 3), 2, True)
    b, wb = design("nine-together")
    record("B-R7b", "delete both singleton words of the reverse direction 2 to 0",
           b, wb, b, directed_fault(wb, 2, 0, True), centre(b, 2, 0), 2)
    return results


def boundary(cases, specs):
    checks = []
    for name, lbl, field, val, ans in (
        ("six-together", "high at 10 fails", 1, F(25,2), False),
        ("six-together", "low at 6 fails on a nonedge", 2, F(7,2), False),
        ("six-together", "closed floor and upper 5 are admitted", 3, 8, True),
        ("six-separate", "lower-open gate at 0 fails", 4, 8, False),
    ):
        c, w = specs[name], cases[name]["words"]
        p = list(centre(c, 0))
        p[field] = val
        point = first_failure(c, w, p, c.rho)
        assert (point is None) == ans
        if point is None:
            ys = [tuple(p[:-1]+[v]) for v in (0, 5)]
        else:
            ys = [point]
        checks.append(dict(condition=lbl, radius=str(c.rho), local_centre=list(map(str,p)),
                           safe=ans, physical_witnesses=[eval_point(c, y, w) for y in ys]))
    for tag, partner in (("six-together", 2), ("six-separate", 3)):
        c, w = specs[tag], cases[tag]["words"]
        p = list(centre(c, 0, partner))
        p[-1] = F(7,2)  # window [2,5]
        assert first_failure(c, w, p, F(3,2)) is None
        p[-1] += F(1,256)
        assert first_failure(c, w, p, F(3,2)) is not None
    for idx,safe in [(0,False),(1,True)]:
        tag = f"roof-{idx}"
        c, w = specs[tag], cases[tag]["words"]
        p = c.pin(0)
        bad = first_failure(c,w,p,3)
        assert (bad is None) == safe
        y = bad or (p[:-1]+(9,))
        assert y[-1] == 9
        checks.append(dict(condition="upper tie with room flag "+str(idx), radius="3",
            local_centre=list(map(str,p)),safe=safe,physical_witnesses=[eval_point(c,y,w)]))
    return checks
