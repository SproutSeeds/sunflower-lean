#!/usr/bin/env bash
# Rebuild the direct proof locally with the pinned Lean 4 toolchain and upstream inputs.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "${1:?Pass the path to the pinned 2026-12-28-capset-sunflower-bound Lean project}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
shasum -a 256 -c "$here/review/source.sha256" >/dev/null
echo 'PASS 261 upstream files'
case "${2:-}" in
  --source-check) exit 0 ;;
  --built) test -f .lake/build/lib/lean/Shannon/SunCertificate.olean && test -f .lake/build/lib/lean/Shannon/RateLimit.olean || exit 1 ;;
  "") xargs lake exe cache get < "$here/review/mathlib-modules.txt"
      lake build Shannon.SunCertificate Shannon.RateLimit ;;
  *) echo "unknown option" >&2; exit 1 ;;
esac
scratch="$(mktemp -d "${TMPDIR:-/tmp}/direct-log.XXXXXXXX")"
echo "Build directory $scratch"
export LEAN_PATH="$scratch"
compile() {
  local path="$1" name
  name="$(basename "$path" .lean)"
  echo "Checking $name"
  cp "$path" "$scratch/$name.lean"
  lake env lean -R "$scratch" -o "$scratch/$name.olean" "$scratch/$name.lean"
}
compile "$here/LogRefinement.lean"
compile "$here/direct/DirectPrice.lean"
for path in "$here"/direct/Direct*.lean; do
  case "$(basename "$path")" in DirectPrice.lean|DirectGain.lean|DirectReview.lean) continue;; esac
  compile "$path"
done
compile "$here/direct/DirectGain.lean"
compile "$here/direct/DirectReview.lean"
cp "$here/review/References.lean" "$scratch/References.lean"
lake env lean -R "$scratch" "$scratch/References.lean" > "$scratch/refs.txt"
python3 -IB "$here/review/check_prices.py" "$scratch/refs.txt"
roots=(Shannon.Flower.Wide.Direct.ordinary Shannon.Flower.Wide.Direct.improved Shannon.Flower.Wide.Direct.strict_gain Shannon.sunflower_rate_tendsto)
lake env leanexport DirectGain -- "${roots[@]}" > "$scratch/direct.jsonl"
shasum -a 256 "$scratch/direct.jsonl"
python3 -IB "$here/review/inspect_export.py" "$scratch/direct.jsonl" "${roots[@]}"
lake env leanchecker --from-export "$scratch/direct.jsonl"
