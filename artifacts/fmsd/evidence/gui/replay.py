"""Rebuild both Dear ImGui drivers in a private directory and check every CSV."""
from pathlib import Path
import csv
import gzip
import io
import os
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LIB = HERE / 'imgui-1.91.9b'
TRACES = HERE / 'traces'


def build_and_run(work):
    cxx = os.environ.get('CXX') or shutil.which('clang++') or shutil.which('g++')
    if not cxx:
        raise SystemExit('Set CXX to a C++17 compiler (Clang or GCC).')
    opts = [cxx, '-std=c++17', '-O2', '-fno-fast-math', '-ffp-contract=off', '-I', str(LIB)]
    def call(args):
        subprocess.run(args, cwd=work, check=True)
    objects = []
    for unit in ('imgui', 'imgui_draw', 'imgui_tables', 'imgui_widgets'):
        obj = unit + '.o'
        call(opts + ['-c', str(LIB / (unit + '.cpp')), '-o', obj])
        objects.append(obj)
    for unit in ('within_gui', 'cross_gui'):
        exe = work / (unit + ('.exe' if os.name == 'nt' else ''))
        call(opts + [str(HERE / (unit + '.cpp'))] + objects + ['-o', str(exe)])
        call([str(exe)])


def read_rows(text):
    table = csv.reader(io.StringIO(text))
    head = next(table)
    return head, [tuple(map(float, row)) for row in table]


def main():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        build_and_run(work)
        produced = sorted(work.glob('*.csv'))
        assert len(produced) == 12
        total = 0
        for f in produced:
            with gzip.open(TRACES / (f.name + '.gz'), 'rt', encoding='ascii') as original:
                saved = read_rows(original.read())
            seen = read_rows(f.read_text(encoding='ascii'))
            assert seen == saved, f.name
            total += len(seen[1])
        assert total == 60928
        print('PASS native GUI replay: 12 configurations, 60,928 rows match the stored traces')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    main()
