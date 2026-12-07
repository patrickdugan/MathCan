#!/usr/bin/env bash
set -euo pipefail
ROOT="${1:-research/resolution_transfer}"
OUT="${2:-/tmp/mcr12}"
mkdir -p "$OUT/logs"
node "$ROOT/mcr12/audit_raw.mjs" "$ROOT" "$OUT"
cmp "$OUT/raw_receipt.json" "$ROOT/mcr12/raw_receipt.json"
node "$ROOT/mcr12/prepare_proofs.mjs" "$ROOT" "$OUT"
for f in "$OUT"/instrumented/*.lean; do
  lean --json "$f" 2>&1 | tee "$OUT/logs/$(basename "$f").log"
done
lean --version > "$OUT/lean_version.txt"
node "$ROOT/mcr12/collect_proofs.mjs" "$ROOT" "$OUT"
