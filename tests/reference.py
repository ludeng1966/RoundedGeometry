"""Independent small-grid replay. The reference solver takes no proposed radius or certificate."""
import os
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
binary = here.parent / ".lake/build/bin" / (os.environ.get("ENDPOINT_EXE","rounded_reference") + (".exe" if sys.platform == "win32" else ""))
data = here / "data"
def statement(bounds, guards, pins):
    """Two channels of input (one difference), endpoints in binary64, output in binary32."""
    head = ["U11E", "2", str(len(guards)), "2"]
    b = [struct.pack(">d", x).hex() for x in bounds]
    w = [struct.pack(">f", x).hex() for pair in guards for x in pair]
    p = [struct.pack(">d", x).hex() for x in pins]
    return " ".join(head + b + w + p) + "\n"

with tempfile.TemporaryDirectory() as temp:
    cases = [
        (data / "pair_open.stmt", "2 open"),
        (data / "pair_max.stmt", "2 closed"),
        (data / "seam_handoff_2d.stmt", "3/134217728 closed"),
    ]
    unit = 2.0**-149
    half = unit / 2
    def add(name, expected, *args):
        p = Path(temp) / (name + ".stmt")
        p.write_text(statement(*args), encoding="ascii")
        cases.append((p, expected))

    # Both walls belong to even rank zero, neither belongs to odd rank one.
    add("even_subnormal", f"1/{2**150} closed", [-half, half, -half, half],
        [(0, 0)], [-0.0, 0.0, 0.0, -0.0])
    add("odd_subnormal", f"1/{2**150} open", [-half, half, half, 3*half],
        [(unit, unit)], [0, unit, 0, unit])
    add("singleton_radius", "0 closed", [0, 0, -half, half],
        [(0, 0)], [0, -half, 0, half])
    add("missing_pin", "EMPTY", [-half, half, 0, unit],
        [(0, 0)], [0, 0, 0, unit])
    add("disconnected", "EMPTY", [-half, half, 0, 2*unit],
        [(0, 0), (2*unit, 2*unit)], [0, 0, 0, 2*unit])
    p = subprocess.run([str(binary), *(str(file) for file, _ in cases)], text=True,
                       capture_output=True, check=True)
    lines = p.stdout.splitlines()
    assert len(lines) == len(cases), (p.stdout, p.stderr)
    for got, (file, expected) in zip(lines, cases):
        assert got == expected, (file, got, expected)
        print(file.stem, got)
    bad = Path(temp) / "malformed.stmt"
    bad.write_text("U11E 2 1 2 0\n", encoding="ascii")
    r = subprocess.run([str(binary), str(bad)], text=True, capture_output=True)
    assert r.returncode == 1 and r.stderr.startswith("REJECT") and not r.stdout, r
    print("PASS", len(cases), "exact endpoint answers and a separate malformed input rejection")

    rat = data / "seam_handoff_2d.rstmt"
    r = subprocess.run([str(binary), "--rational", str(rat)], text=True,
                       capture_output=True, check=True)
    assert r.stdout.splitlines() == ["3/134217728 closed"], r
    fields = rat.read_text(encoding="ascii").split()
    fields[3] = "0"
    bad.write_text(" ".join(fields), encoding="ascii")
    r = subprocess.run([str(binary), "--rational", str(bad)], text=True, capture_output=True)
    assert r.returncode == 1 and r.stderr.startswith("REJECT") and not r.stdout, r
    print("PASS rational seam 3/134217728 closed and zero-denominator rejection")
