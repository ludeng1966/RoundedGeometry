"""Exact rational boundary oracle for the native rank adapter.

The oracle generates neighboring values from bit patterns (binary32/64)
or a direct bin/fraction decomposition (toy formats). It labels each
point locally by its known distance to the two neighbors, without
reimplementing rank search. Signed zeros denote the same mathematical rank.
"""
from fractions import Fraction as Q
from pathlib import Path
from random import Random
from struct import unpack
from subprocess import run
import sys
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parent.parent
exe = root / ".lake/build/bin" / ("rounded_reference.exe" if sys.platform == "win32" else "rounded_reference")
standard = {(24, -126, 127): (4, ">f"), (53, -1022, 1023): (8, ">d")}


def last_rank(fmt):
    p, low, high = fmt
    return ((high - low + 2) << (p-1)) - 1


def center(fmt, k):
    if k < 0:
        return -center(fmt, -k)
    p, low, high = fmt
    if k == last_rank(fmt)+1:
        return Q(2)**(high+1)
    if fmt in standard:
        n, fmtcode = standard[fmt]
        return Q.from_float(unpack(fmtcode, k.to_bytes(n, "big"))[0])
    base = 1 << (p-1)
    exponent, frac = divmod(k, base)
    if exponent == 0:
        return Q(frac, base) * Q(2)**low
    return Q(base+frac, base) * Q(2)**(low+exponent-1)


def edges(fmt):
    p, low, high = fmt
    last = last_rank(fmt)
    if fmt not in standard:
        return list(range(-last-1, last+1))
    rng = Random(p)
    base = 1 << (p-1)
    ranks = {0, 1, 2, last, last-1, last-2}
    for j in [1, 2, 3, 1-low, 2-low, high-low, high-low+1]:
        ranks.update(j*base+k for k in range(-3, 4))
    ranks.update(rng.randrange(last) for _ in range(160))
    return sorted(ranks | {-i-1 for i in ranks})


def check(fmt, file):
    p, low, high = fmt
    last = last_rank(fmt)
    rows, expected = [], []
    for k in edges(fmt):
        a, b = center(fmt,k), center(fmt,k+1)
        assert a < b
        for t in (0, 3, 4, 5, 8):
            x = a+(b-a)*Q(t, 8)
            winner = k if t < 4 or (t == 4 and k % 2 == 0) else k+1
            rows.append(f"{p} {low} {high} {x.numerator} {x.denominator}")
            expected.append(f"{winner} {center(fmt,winner)}" if abs(winner)<=last else "OVERFLOW")
    file.write_text("\n".join(rows)+"\n",encoding="ascii")
    out=run([str(exe), "--round", str(file)],capture_output=True, text=True, check=True)
    actual=out.stdout.splitlines()
    assert len(actual)==len(expected), (fmt,len(actual),len(expected))
    for i,(want,got) in enumerate(zip(expected,actual)):
        if want!=got:
            raise AssertionError((fmt,rows[i],want,got))
    print(fmt,len(actual),"samples,",len(actual)//5,"exact midpoints,",expected.count("OVERFLOW"),"overflow")
    return len(actual)


def main():
    if not __debug__:
        sys.exit("Enable Python assertions.")
    formats = [(2,0,0),(2,-3,3),(3,-4,2),(4,1,5),(5,-8,5),*standard]
    with TemporaryDirectory() as temp:
        file=Path(temp)/"cases.txt"
        n=sum(check(fmt,file) for fmt in formats)
        for bad in ["1 -1 2 1 3","2 1 0 1 2","2 -1 2 0 0","2 -1 2 3 -4","not a rank"]:
            file.write_text(bad+"\n",encoding="ascii")
            p=run([str(exe),"--round",str(file)],capture_output=True,text=True)
            assert p.returncode==1 and p.stdout=="" and p.stderr.startswith("REJECT"), (bad,p)
        print("PASS",n,"rank comparisons,",n//5,"midpoints, 5 malformed rows rejected")


if __name__ == "__main__":
    main()
