"""Compare the Lean row generator to the R4.7 tick construction and scan both tracks.

The reference builder below is from evidence/rows.py in the counting paper.
The scanner sees only endpoints, the clip and the probe coordinates.
"""
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import subprocess
import sys
import tempfile

from geometry import Geometry, scan

def serial(r,cs,b,parallel=False):
    m=len(cs); assert r>=1 and m>=1 and b in range(3)
    J=(2*m-2 if parallel else 6*m-2)
    f=r+(J+1).bit_length()+10
    X=1<<(r+3)
    g=Geometry(f,0,4*(1<<r),X); L=g.L
    ends=[(-2*X*L,(-X-2)*L),(-7*L,-4*L)]
    span=ends[0][0],ends[1][1]
    def cut(lit):
        T=1<<(abs(lit)+3)
        return -T*L+L//2+int((lit>0)!=parallel)*(T//2)
    for c,row in enumerate(cs):
        if parallel:
            g.strip(*span,2*c,[cut(l) for l in row])
            if c+1<m:
                for e in ends:g.strip(*e,2*c+1)
            continue
        assert 1<=len(row)<=3
        for j,l in enumerate(tuple(row)+(row[0],)*(3-len(row))):
            g.strip(*span,6*c+2*j,[cut(l)])
        for a in [1,3]:
            for e in ends:g.strip(*e,6*c+a)
        if c+1<m:g.strip(*ends[1-c%2],6*c+5)
    if b>=1:g.add(*ends[0],-5*L,-7*L//2+2)
    if b>=2:g.add(*ends[m%2],-7*L//2+4*J+2,-3*L)
    left=-3*X*L//2; right=-13*L//2
    g.probes=[(g.rk(left),g.rk(-9*L//2)),
              (g.rk((left,right)[m%2]),g.rk(-9*L//2+4*J))]
    if b==2:
        g.probes=[(g.rk(left),g.rk(-19*L//4+L//64)),
                  (g.rk((left,right)[m%2]),g.rk(-17*L//4-L//64))]
    return g


def cases():
    rng = Random(42516)
    serial_inputs = [(4, [(1, 2, 3), (sign, 2, 4)]) for sign in (1, -1)]
    serial_inputs.extend([(1, [(1,), (-1,)]), (1, [(1,)]),
                          (1, [(1, -1)]), (2, [(1, 1, -1), (-2, -2, -2)])])
    for r, m, _ in product(range(1, 6), range(1, 5), range(4)):
        cs = [tuple(rng.choice((-1, 1))*rng.randrange(1, r+1)
                    for _ in range(rng.randint(1, 3))) for _ in range(m)]
        serial_inputs.append((r, cs))
    for r, cs in serial_inputs:
        padded = [tuple(c) + (c[0],)*(3-len(c)) for c in cs]
        for b in range(3):
            yield "S", r, b, padded
        yield "D", r, 2, padded
    for r in range(1, 6):
        for m in range(1, 5):
            for _ in range(4):
                yield "M", r, 0, [tuple(rng.randint(1, r) for _ in range(2)) for _ in range(m)]
    yield "M", 2, 0, [(1, 2), (2, 1), (1, 1)]
    yield "M", 1, 0, [(1, 1)]


def verify_case(it, mode, r, b, cs):
    p, size, x0, x1, z0, z1, px, pz, qx, qz, n, value, models, offset, decoded = map(
        int, next(it).split())
    parallel = mode == "M"
    bits = r + int(mode == "D")
    ref = serial(bits, cs, b, parallel)
    assert (p, size) == (ref.f, 1 << bits)
    assert [x0, x1, z0, z1] == [ref.rk(x) for axis in ref.box for x in axis]
    if b == 2:
        assert [(px, pz), (qx, qz)] == ref.probes
    actual = Counter(tuple(map(int, next(it).split())) for _ in range(n))
    expected = Counter(tuple(ref.rk(x) for x in w) for w in ref.output_words)
    assert actual == expected, (mode, r, b, cs, actual-expected, expected-actual)
    frames, _ = scan(ref)
    fails = [sum(not any(a[abs(t)-1] == (t > 0) for t in c) for c in cs)
             for a in product((False, True), repeat=bits)]
    assert models == fails.count(0)
    if parallel:
        assert offset == size + sum(x != y for x, y in cs)*size//4
        predicted = models + offset
    else:
        assert offset == sum(fails)
        predicted = (size + offset, 1 + offset, 2 + offset - size + models - int(models > 0))[b]
        assert n == 11*len(cs) - 1 + b
    assert decoded == (models//2 if mode == "D" else models)
    assert all(k == value == predicted and (b != 2 or reach == (models > 0))
               for k, reach in frames), (mode, cs, value, frames)
    return n, value


def main():
    if not __debug__:
        sys.exit("Enable Python assertions")
    exe = Path(__file__).resolve().parents[3] / ".lake/build/bin/row_words"
    if sys.platform == "win32":
        exe = exe.with_suffix(".exe")
    data = list(cases())
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "inputs.txt"
        lines = [" ".join(map(str, (mode, r, b, *(x for c in cs for x in c))))
                 for mode, r, b, cs in data]
        path.write_text("\n".join(lines)+"\n", encoding="ascii")
        out = subprocess.run([str(exe), str(path)], capture_output=True, check=True, text=True)
        for invalid in ["S 1 2 1 -1 0", "M 1 0 1 2", "S 2 3 1 1 2", "D 1 2"]:
            path.write_text(invalid+"\n", encoding="ascii")
            assert subprocess.run([str(exe), str(path)], capture_output=True).returncode == 1
    it = iter(out.stdout.splitlines())
    records = [verify_case(it, *args) for args in data]
    assert next(it, None) is None
    values = [v for _, v in records]
    assert values[:3] == [20, 5, 2] and values[4:7] == [20, 5, 1]
    print("PASS opening", values[:3], values[4:7])
    print("PASS rows", len(data), "layouts,", 2*len(data), "tracks,",
          4*sum(n for n, _ in records), "endpoint ranks,", "4 invalid inputs rejected")


if __name__ == "__main__":
    main()
