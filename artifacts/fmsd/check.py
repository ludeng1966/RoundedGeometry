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
cmd.add_argument('--live',action='store_true',help='compile the local C++17 solver and run Z3')
cmd.add_argument('--gui', action='store_true', help='rebuild Dear ImGui and compare all 60,928 frames')
cmd.add_argument('--experiments',action='store_true',help='run the independent experimental supplement only')
cmd.add_argument('--decode',action='store_true',help='also decode the five LAZ tiles with laspy and lazrs')
cmd.add_argument('--unified',action='store_true',help='run the shared project verification by itself')
cmd.add_argument('--bridge', action='store_true', help='check the endpoint and count theorems in a new temporary Lean project')
cmd.add_argument('--critical',action='store_true',help='read back supplement C1-C4 from recorded programs and grids (Python only)')
cmd.add_argument('--layers',action='store_true',help='rebuild CriticalLayers, run its tests and check the regenerated records')
cmd.add_argument('--scene',action='store_true',help='build the named-program comparator and replay its proofs and examples')
args=cmd.parse_args()
if not __debug__:
    sys.exit('Checks require assertions. Disable Python optimization.')
if sum(map(int,(args.integrity,args.critical,args.layers,args.scene,args.unified,args.bridge,args.experiments)))>1:
    sys.exit('Run the named verification suites separately.')
if args.integrity:
    table=(root/'SHA256SUMS').read_text(encoding='utf8').splitlines()
    for line in table:
        digest,name=line.split('  ',1)
        if hashlib.sha256((root/name).read_bytes()).hexdigest()!=digest:
            sys.exit('File mismatch in '+name)
    print('PASS',len(table),'source and evidence files')
    sys.exit(0)
if args.layers or args.critical or args.scene:
    inner = repo_root/'critical_layers'/'CriticalLayers'
    call = [sys.executable,'-X','utf8','-B','-u']
    if args.scene or args.layers:
        if not shutil.which('lake'):
            sys.exit('Please put the complete Lean 4.37.0 bin directory on PATH.')
        subprocess.run(call+['verify.py','--integrity'],cwd=inner,check=True)
    if args.scene:
        subprocess.run(call+[str(repo_root/'critical_layers'/'scene'/'verify.py')],cwd=root,check=True)
    else:
        if args.layers:
            subprocess.run(call+['verify.py'],cwd=inner,check=True)
            for name in ('fixtures.tsv','tests/grid.jsonl','tests/adaptive.json','tests/hierarchy.json'):
                if (inner/'rerun'/name).read_bytes()!=(inner/'records'/name).read_bytes():
                    sys.exit('Stored and freshly generated records differ: '+name)
        subprocess.run(call+['evidence/layer_checks.py'],cwd=root,check=True)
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
def run(where,*argv):
    print('Running',*argv,flush=True)
    subprocess.run(argv,check=True,cwd=where)
def check(filename,*args):
    run(root,sys.executable,'-X','utf8','-B','-u','evidence/'+filename+'.py',*args)

check('layer_checks')
check('stability')
check('process_records')
if args.experiments:
    if not shutil.which('lake'):
        sys.exit('Put the Lean 4.37.0 bin directory on PATH before running this test.')
    run(repo_root,'lake','build','rn32_margin_checker')
    check('extra/endpoints')
    check('marked_counts')
    check('extra/inject')
    check('extra/phase')
    check('extra/tiles',*(['--decode'] if args.decode else []))
    check('extra/derived')
    print('PASS four additional experiments and supplement tables')
    sys.exit(0)
if args.decode:
    sys.exit('Use --decode with --experiments.')

check('marked_counts')
for name in ('endpoint_pair','critical','seam','barrier','figure_checks','handoff','motion','partitions','synthesize_witness','waymo_check'):
    check(name)
check('experiments')
if args.gui:
    check('gui/replay')
check('local_checks',*(['--live'] if args.live else []))
if args.lean:
    if not shutil.which('lake'):
        sys.exit('Use Lean 4.37.0 with lake on PATH.')
    run(repo_root,sys.executable,'-X','utf8','-B','-u','verify.py','--proofs')
    run(repo_root,'lake','build','rn32_reference','rn32_margin_checker')
    check('reference')
    check('replay')
check('extra/derived')
print('PASS all selected checks')
