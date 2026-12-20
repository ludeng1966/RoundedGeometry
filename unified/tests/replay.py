"""Run the focused Lean certificate suite after "lake build" in the package root."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

p=Path(__file__).resolve().parent
d=p/'data'
exe=p.parent/'.lake/build/bin'/('rn32_margin_checker'+('.exe' if sys.platform=='win32' else ''))
assert exe.exists(), 'First run lake build at the project root.'
n=0
def test(name,eps,witness,ok=True):
    global n
    arg='@'+str(d/witness) if isinstance(witness,Path) else witness
    t=run([str(exe),str(d/name),eps,arg],capture_output=True,text=True)
    msg=t.stdout.strip()
    print(name,eps,(witness.name if isinstance(witness,Path) else 'inline'),msg[:42],flush=True)
    assert t.returncode==int(not ok) and msg.startswith('ACCEPT' if ok else 'REJECT'), (msg,t.stderr)
    n+=1

with TemporaryDirectory() as tmp:
    for key in ['pair_open','pair_max']:
        eps,c=(d/(key+'.queries')).read_text().strip().split(' ',1)
        test(key+'.stmt',eps,c)
        w=Path(key+'.quotient')
        test(key+'.stmt','2',w)
        fake=Path(tmp)/(key+'-mutant.quotient')
        s=(d/w).read_text().split(';')
        s[1]='9,'+s[1].split(',',1)[1]
        fake.write_text(';'.join(s))
        test(key+'.stmt','2',fake,False)
    test('seam_handoff_2d.rstmt','1/67108864',Path('seam_handoff_2d.qcert'))
    # The edge primitive checks the first pin. Reverse the same path to put
    # the point responsible for the upper bound first.
    test('seam_return.rstmt','3/134217728',Path('seam_max.cert'))
    test('seam_return.rstmt','1/67108864',Path('seam_max.cert'),False)
    test('seam_return.rstmt','1/33554432',Path('seam_max.cert'),False)
    test('sensor_handoff_8d.rstmt','3/1000',Path('upper.cert'))
    test('sensor_handoff_8d.rstmt','31/10000',Path('control.cert'))
    test('sensor_handoff_8d.rstmt','3/1000',Path('control.cert'),False)
    test('sensor_handoff_8d.rstmt','3/1000',Path('sensor_max.cert'))
    test('oblique_detour_5d.stmt','29',Path('hcut.cert'))
    test('oblique_detour_5d.stmt','0',Path('hcut.cert'),False)
    test('voxel_16pts.las100','7/800',Path('voxel_16pts_las100_open.cert'))
    test('voxel_16pts.stmt','9395241/1073741824',Path('voxel_16pts_stmt_open.cert'))
    test('voxel_16pts.stmt','7/800',Path('stmt-yes-7_800.cert'))
print('PASS',n,'expected decisions')
