#!/usr/bin/env bash
# Run after verify.sh, from a trusted checkout with the pinned Lean toolchain.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
prefix=$(lean --print-prefix)
export PATH="$prefix/bin:$PATH"
lp=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$lp"
base="$PWD/.lake"
out=$(mktemp -d "$base/replay.XXXXXXXX")
echo "Replay working directory: $out"
roots=(SunflowerBounds.five_fourths SunflowerBounds.weighted SunflowerBounds.forcing_bound
  Five.sp_bound Five.top_layer Five.local_limit Windows.block_layer Windows.block_sp
  Windows.block_padded Windows.partition_cover Scale.equation15)
modules=(Solution Mixed Mean ThreeWays Effective FiveRank FiveLimit)
leanchecker -v "${modules[@]}"
echo 'PASS module replay'
proof="$out/proofs.jsonl"
leanexport "${modules[@]}" -- "${roots[@]}" > "$proof"
leanexport "${modules[@]}" -- "${roots[@]}" | cmp - "$proof"
echo 'PASS identical exports'
python3 -B - "$proof" <<'PY'
import hashlib,sys
with open(sys.argv[1], 'rb') as f:
    digest=hashlib.sha256()
    for block in iter(lambda:f.read(1048576), b''):
        digest.update(block)
    print('SHA256', digest.hexdigest())
PY
leanchecker --from-export "$proof"
echo 'PASS leanchecker'
leanchecker-paranoid --from-export "$proof"
echo 'PASS leanchecker-paranoid'
lean4lean --import "$proof"
echo 'PASS lean4lean'
con-ron --verified --jobs=3 "$proof"
echo 'PASS con-ron'
mkdir -p "$out/checker"
touch "$out/axioms.txt"
config="$PWD/nanoda.json"
cd "$out/checker"
nanoda_bin "$config" < "$proof"
echo 'PASS nanoda'
