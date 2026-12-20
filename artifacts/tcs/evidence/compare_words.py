"""Compare the Lean generator with the independent Python scan inputs.

The order of words in a union is immaterial. Multiplicities, endpoints,
clipping, precision, anchor range, both probes and the truth value are
compared for each normalized instance in the 75-case suite.
"""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from collections import Counter

from eight import build, normalize, truth


def main():
    if not __debug__:
        sys.exit("Enable Python assertions to run the comparison.")
    here = Path(__file__).resolve().parent
    binary = here.parents[2] / ".lake/build/bin/guard_words"
    if sys.platform == "win32":
        binary = binary.with_suffix(".exe")
    records = json.loads((here / "eight_row.json").read_text(encoding="utf8"))
    cases, lines = [], []
    for prefix, clauses, q_norm, expected, _ in records:
        q, rows = normalize(prefix, clauses)
        assert q_norm == q and truth(q, rows) == expected
        rows = [tuple(c) + (c[0],) * (3-len(c)) for c in rows]
        assert all(len(c) == 3 for c in rows)
        cases.append((q, rows, expected))
        lines.append(" ".join([q] + [str(x) for c in rows for x in c]))
    assert len(cases) == 75
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "prefixes.txt"
        src.write_text("\n".join(lines) + "\n", encoding="ascii")
        output = subprocess.run([str(binary), str(src)], check=True,
                                stdout=subprocess.PIPE, text=True).stdout.splitlines()
        src.write_text("E 0 1 -1 1 -1 -1\n", encoding="ascii")
        malformed = subprocess.run([str(binary), str(src)], capture_output=True)
        assert malformed.returncode == 1
    it = iter(output)
    num = total = 0
    for ix, (q, rows, expected) in enumerate(cases):
        fields = list(map(int, next(it).split()))
        assert len(fields) == 16 and fields[-1] == int(expected), (ix, fields)
        for j, options in enumerate(({}, {"merge": True}, {"translated": True})):
            g = build(q, rows, **options)
            lim = [t for axis in g.lim for t in axis]
            probes = [t for x, z in g.probes for t in (g.start+g.probe_slice, x, z)]
            assert fields[:12] == [g.f, g.N, *lim, *probes], (ix, j, fields)
            assert 2*g.start == g.N
            size = fields[12+j]
            actual = Counter(tuple(map(int, next(it).split())) for _ in range(size))
            wanted = Counter(tuple(map(g.rk, w)) for w in g.output_words)
            assert actual == wanted, (ix, j, actual-wanted, wanted-actual)
            num += 1
            total += size
    assert next(it, None) is None
    print("PASS Lean/Python", len(cases), "formulas,", num, "lists,", total,
          "rectangles,", 4*total, "endpoint ranks; invalid literal rejected")


if __name__ == "__main__":
    main()
