"""Audit a Lean 4 export without evaluating proof terms. Replay checks those terms."""
import json
from pathlib import Path
import sys


def inspect(path, roots):
    names = {0: ""}
    axioms, theorems = set(), set()
    with Path(path).open("rb") as f:
        header = json.loads(next(f))
        if header["meta"]["format"]["version"] != "3.1.0":
            raise ValueError("Unrecognized format")
        for line in f:
            if line.startswith(b'{"in":'):
                entry = json.loads(line)
                node = entry.get("str", entry.get("num"))
                prefix = names[node["pre"]]
                name = node["str"] if "str" in node else str(node["i"])
                names[entry["in"]] = prefix + "." + name if prefix else name
            elif line.startswith(b'{"thm":'):
                theorems.add(names[json.loads(line)["thm"]["name"]])
            elif line.startswith(b'{"axiom":'):
                axioms.add(names[json.loads(line)["axiom"]["name"]])
    if "LcmBridge.Law" in names.values():
        raise ValueError("The earlier external limit hypothesis occurs in the export")
    if axioms != {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError(axioms)
    missing = set(roots) - theorems
    if not roots or missing or len(roots)!=len(set(roots)):
        raise ValueError(("Empty, duplicate or missing theorem",missing))
    print("PASS",len(roots),"distinct theorem declarations present")
    print("PASS no LcmBridge.Law name in exported proof closure")
    print("PASS axioms exactly",*sorted(axioms))


if __name__ == "__main__":
    inspect(sys.argv[1], sys.argv[2:])
