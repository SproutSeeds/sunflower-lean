from pathlib import Path
import os, tempfile, hashlib, sys, re, subprocess
source=Path(__file__).resolve().parents[1]
proof=source/'direct.jsonl'
def sha():
    with proof.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def require(b):
    if not b: raise RuntimeError("verification failed")
pin=(source/'review/direct.sha256').read_text().split()[0]
require(sha()==pin)
print("SHA256",pin,flush=True)
with tempfile.TemporaryDirectory() as d:
    work=Path(d)/'verify'
    work.mkdir()
    ax=Path(d)/'axioms.txt';ax.touch()
    settings=(source/'review/nanoda.json').read_text()
    (work/'single.json').write_text(settings)
    with proof.open('rb') as f:
        subprocess.run(['nanoda_bin','single.json'],cwd=work,stdin=f,check=True)
    names=sorted(n.removesuffix('.{u}') for n in re.findall(r'^axiom (\S+)',ax.read_text(),re.M))
    require(names==['Classical.choice','Quot.sound','propext'])
    print('PASS nanoda axioms',*names,flush=True)
    require(sha()==pin)
    print('PASS nanoda direct.jsonl',flush=True)
