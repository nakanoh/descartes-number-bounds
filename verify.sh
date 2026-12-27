#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
ulimit -s 65536 2>/dev/null || true

# Finish the expensive closed computations one at a time.
for file in Descartes/Certificate*.lean; do
  name="${file%.lean}"
  lake build --wfail "${name//\//.}"
done
lake build --wfail
lake env lean Audit.lean
lake env lean -s65536 --run tools/Count.lean
while IFS= read -r file; do
  name="${file%.lean}"
  lake env leanchecker -v "${name//\//.}"
done < <(find Descartes -name '*.lean' -type f | LC_ALL=C sort)
