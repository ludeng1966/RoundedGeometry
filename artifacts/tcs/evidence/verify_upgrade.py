"""Rebuild and replay the R4.9 Upgrade module against the unified repository root."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
base = here.parents[2]
allow = {'propext', 'Classical.choice', 'Quot.sound'}


def digest(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main() -> None:
    if not __debug__:
        sys.exit('Use Python without -O.')
    env = dict(os.environ)
    for k in ('LEAN_PATH', 'LEAN_SRC_PATH', 'PYTHONPATH', 'PYTHONOPTIMIZE'):
        env.pop(k, None)
    if env.get('LEAN_BIN'):
        env['PATH'] = env['LEAN_BIN'] + os.pathsep + env['PATH']
    lean_exe = shutil.which('lean', path=env.get('PATH'))
    if lean_exe:
        try:
            prefix = subprocess.check_output([lean_exe, '--print-prefix'], env=env, text=True).strip()
            real_bin = Path(prefix) / 'bin'
            if real_bin.is_dir():
                env['PATH'] = str(real_bin) + os.pathsep + env['PATH']
        except Exception:
            pass
    lake = shutil.which('lake', path=env.get('PATH'))
    if not lake:
        sys.exit('Put Lean 4.37.0 and Lake on PATH or set LEAN_BIN.')
    subprocess.run([sys.executable, '-B', str(base / 'verify.py'), '--integrity'], env=env, cwd=base, check=True)
    names = re.findall(r'^#print axioms (\S+)', (here / 'UpgradeAudit.lean').read_text(encoding='utf-8'), re.M)
    declared = re.findall(r'^theorem (\w+)', (here / 'Upgrade.lean').read_text(encoding='utf8'), re.M)
    assert sorted(declared) == sorted(n.split('.')[-1] for n in names) and len(names) == len(set(names))
    logs = here / 'upgrade-rerun'
    logs.mkdir(exist_ok=True)
    summary = dict(
        base_manifest=digest(base / 'SHA256SUMS'),
        sources={n: digest(here / n) for n in ('UpgradeAudit.lean', 'Upgrade.lean', 'verify_upgrade.py')},
        steps=[],
    )
    with tempfile.TemporaryDirectory(prefix='upgrade-') as tmp:
        root = Path(tmp)
        for row in (base / 'SHA256SUMS').read_text(encoding='utf-8').splitlines():
            sig, name = row.split('  ', 1)
            dest = root / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(base / name, dest)
            assert digest(dest) == sig
        shutil.copyfile(here / 'UpgradeAudit.lean', root / 'UpgradeAudit.lean')
        shutil.copyfile(here / 'Upgrade.lean', root / 'Upgrade.lean')
        with (root / 'lakefile.lean').open('a', encoding='utf8', newline='\n') as lakefile:
            lakefile.write('\nlean_lib Upgrade\n')
        tasks = [
            ('version', ['env', 'lean', '--version']),
            ('build', ['build', '+Upgrade']),
            ('audit', ['env', 'lean', 'UpgradeAudit.lean']),
            ('fresh', ['env', 'leanchecker', '-v', '--fresh', 'Upgrade']),
            ('paranoid', ['env', 'leanchecker-paranoid', '-v', '--fresh', 'Upgrade']),
        ]

        def step(task):
            label, args = task
            print('Running lake', ' '.join(args), flush=True)
            result = subprocess.run([lake, *args], cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            text = result.stdout.decode('utf-8', 'replace').replace(str(root), '[temporary project]')
            (logs / (label + '.log')).write_text(text, encoding='utf-8', newline='\n')
            if result.returncode:
                print(text[-3200:])
                sys.exit(result.returncode)
            if label == 'version':
                assert '4.37.0' in text
            elif label == 'audit':
                found = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text)
                assert sorted(names) == sorted(n for n, _ in found), text
                for name, deps in found:
                    assert set(deps.replace(',', ' ').split()) <= allow, (name, deps)
                summary['audited'] = len(found)
            elif label == 'build':
                assert 'warning:' not in text and 'Upgrade' in text, text[-1200:]
            else:
                assert 'Upgrade' in text, text[-1200:]
            print('PASS', label, flush=True)
            return {'argv': ['lake', *args], 'exit_code': 0, 'log': label + '.log'}

        summary['steps'].extend(map(step, tasks[:3]))
        with ThreadPoolExecutor(max_workers=2) as pool:
            summary['steps'].extend(pool.map(step, tasks[3:]))
    (logs / 'results.json').write_text(json.dumps(summary, indent=2) + '\n', encoding='utf-8', newline='\n')
    print('PASS', len(names), 'named declarations and both fresh replays')


if __name__ == '__main__':
    main()
