"""Check the project structure, axiom reports and six exact arithmetic runs."""
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

if not __debug__ or sys.version_info < (3, 10):
    raise SystemExit("Use Python 3.10 or later without -O")
here = Path(__file__).resolve().parent
assert here == Path.cwd(), "Run from the project directory"
assert (here / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0'
pin = 'b19a33db3379b26e9dd8e640ee93c4f0548fca0a'
manifest = json.loads(Path('lake-manifest.json').read_text())
assert [d['rev'] for d in manifest['packages'] if d['name'] == 'mathlib'] == [pin]
assert all(re.fullmatch('[a-f0-9]{40}', d['rev']) for d in manifest['packages'])
modules = json.loads(re.search(r'^roots = (.*)$', Path('lakefile.toml').read_text(), re.M)[1])
assert len(set(modules)) == len(modules) == 38
cfg = json.loads(Path('comparator.json').read_text())
permitted = {'propext', 'Classical.choice', 'Quot.sound'}
assert set(cfg['permitted_axioms']) == permitted
names = ['SunflowerBounds.' + s for s in ('five_fourths', 'weighted', 'forcing_bound')]
assert cfg['theorem_names'] == names
assert (cfg['challenge_module'], cfg['solution_module']) == ('Challenge', 'Solution')
assert set(p.stem for p in here.glob('*.lean')) == set(modules) | {'Sunflower','Challenge','Solution'}
audit = []
for source in sorted(here.glob('*.lean')) + sorted((here / 'Sunflower').glob('*.lean')):
    body = source.read_text()
    assert not source.is_symlink() and body.startswith('module\n'), source
    assert len(body.splitlines()) <= 10000
    imports = set(re.findall(r'^(?:public )?import (\S+)', body, re.M))
    if source.name == 'Challenge.lean':
        assert imports == {'Mathlib'}
        assert len(body.splitlines()) < 1000 and len(body.encode()) < 102400
        assert len(re.findall(r'\bsorry\b', body)) == 3
        continue
    assert 'Challenge' not in imports
    assert not re.search(r'\b(sorry|admit|axiom|sorryAx|native_decide|unsafe|run_tac|extern)\b',body), source
    if source.stem in modules:
        audit.extend(re.findall(r'^#print axioms (\S+)$',body,re.M))
assert len(audit) == len(set(audit)) == 49
audit += names
with TemporaryDirectory(dir=here/'.lake') as tmp:
    probe = Path(tmp) / 'Report.lean'
    probe.write_text('import Solution\nimport Mixed\nimport Mean\nimport ThreeWays\n'
                     'import Effective\nimport FiveLimit\nimport FiveRank\n' +
                     ''.join(f'#print axioms {name}\n' for name in audit))
    text = subprocess.check_output(['lake','env','lean',str(probe)], text=True)
    records = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", text, re.M)
    assert [name for name,_ in records] == audit, text
    assert all(set(ax.split(', ')) <= permitted for _,ax in records), text
    print(text.rstrip())
print(f'PASS {len(audit)} declarations, standard axioms only')
for name in ('finite','blocks','direct','constants','threshold','dyadic'):
    proc = subprocess.run([sys.executable,'-B',f'numerics/{name}.py'], check=True,
                          stdout=subprocess.PIPE)
    assert proc.stdout == Path(f'numerics/expected/{name}.txt').read_bytes(), name
    print('PASS',name)
print('PASS local verification')
