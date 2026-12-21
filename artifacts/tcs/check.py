"""Checks for this source supplement. Use --help for optional checks."""
import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys

root=Path(__file__).resolve().parent
repo_root=root.parents[1]
cmd=argparse.ArgumentParser(description=__doc__)
cmd.add_argument('--integrity',action='store_true',help='verify the extracted files only, before editing or compiling')
cmd.add_argument('--lean',action='store_true',help='also build Lean and run the proof checks')
cmd.add_argument('--full',action='store_true',help='scan all 75 quantified instances instead of the two tabulated runs')
cmd.add_argument('--experiments',action='store_true',help='run the independent experimental supplement only')
cmd.add_argument('--unified',action='store_true',help='run the shared project verification by itself')
cmd.add_argument('--bridge', action='store_true', help='check the endpoint and count theorems in a new temporary Lean project')
cmd.add_argument('--upgrade',action='store_true',help='build and replay the R4.9 Lean extension (33 theorems) in a temporary project')
args=cmd.parse_args()
if args.upgrade:
    subprocess.run([sys.executable,'-X','utf8','-B',str(root/'evidence'/'verify_upgrade.py')],cwd=root,check=True)
    sys.exit(0)
if args.integrity:
    table=(root/'SHA256SUMS').read_text(encoding='utf8').splitlines()
    for line in table:
        digest,name=line.split('  ',1)
        if hashlib.sha256((root/name).read_bytes()).hexdigest()!=digest:
            sys.exit('File mismatch in '+name)
    print('PASS',len(table),'source and evidence files')
    sys.exit(0)
if args.bridge:
    subprocess.run([sys.executable,'-X','utf8','-B',str(repo_root/'bridge'/'verify.py')],cwd=root,check=True)
    sys.exit(0)
if args.unified:
    shared = repo_root
    if not shutil.which('lake'):
        sys.exit('Please put the Lean 4.37.0 bin directory on PATH.')
    subprocess.run([sys.executable, '-X', 'utf8', '-B', str(shared/'verify.py')], cwd=shared, check=True)
    sys.exit(0)
if not __debug__:
    sys.exit('Checks require assertions. Disable Python optimization.')
def run(where,*argv):
    print('Running',*argv,flush=True)
    subprocess.run(argv,check=True,cwd=where)
def check(filename,*args):
    run(root,sys.executable,'-X','utf8','-B','-u','evidence/'+filename+'.py',*args)

check('process_records')
check('width_check')
check('spectrum_check')
check('parity_endpoint')
check('canonical')
check('metric_check')
check('unit_bypass',*([] if args.full else ['--quick']))
if args.experiments:
    check('extra/flood')
    check('extra/wiring')
    check('extra/derived')
    print('PASS two additional experiments and supplement tables')
    sys.exit(0)

check('rows')
check('parity_check')
check('diagram_checks')
check('phase_bench')
check('eight',*([] if args.full else ['--quick']))
if args.lean:
    if not shutil.which('lake'):
        sys.exit('Use Lean 4.37.0 with lake on PATH.')
    run(repo_root,sys.executable,'-X','utf8','-B','-u','verify.py','--proofs')
    run(repo_root,'lake','build','guard_words','row_words')
    check('compare_words')
    check('compare_rows')
    check('unit_bypass','--lean')

check('extra/derived')
print('PASS all selected checks')
