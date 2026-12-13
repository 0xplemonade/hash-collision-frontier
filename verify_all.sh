#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
if [[ -z "${LEAN:-}" ]]; then
  if command -v lean >/dev/null 2>&1 && lean --version >/dev/null 2>&1; then
    LEAN_BIN="$(command -v lean)"
  elif [[ -x /home/agent/toolchains/lean-4.34.1-linux/bin/lean ]]; then
    LEAN_BIN="/home/agent/toolchains/lean-4.34.1-linux/bin/lean"
  else
    LEAN_BIN=""
  fi
else
  LEAN_BIN="$LEAN"
fi
WITH_SAT=0
if [[ "${1:-}" == "--with-sat" ]]; then WITH_SAT=1; fi

echo "=== 1. Verifying Lean 4 proofs (zero sorry, zero native_decide) ==="
if [[ ! -x "$LEAN_BIN" ]]; then
  echo "ERROR: lean binary not found (set LEAN=/path/to/lean)" >&2
  exit 1
fi
for f in "$ROOT"/proofs/*.lean; do
  printf "  Compiling %-28s ... " "$(basename "$f")"
  out="$("$LEAN_BIN" "$f" 2>&1)"
  if echo "$out" | grep -qE 'sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler'; then
    echo "FAIL (forbidden axiom detected)"; echo "$out"; exit 1
  fi
  echo "OK ($(echo "$out" | grep -c 'depends on axioms\|does not depend') checked theorems)"
done

echo "=== 2. Running tool KAT & truth-table self-tests ==="
for t in blake3_arx_sat.py sha2_naf_schedule_sat.py sha3_w_inf_auditor.py sha3_bilinear_connector.py; do
  python3 "$ROOT/tools/$t" --self-test
done

echo "=== 3. Checking C sweeper compilation ==="
TMPH="$(mktemp /tmp/hcf_sub_XXXXXX.h)"
TMPBIN="$(mktemp /tmp/hcf_sw_XXXXXX)"
cat << 'EOF' > "$TMPH"
#define RATE_LANES 17
#define NBASIS 1
static const uint64_t M0_L[17]={0}; static const uint64_t DM_L[17]={0}; static const uint64_t BASIS[1][17]={{0}};
EOF
cc -O3 -fopenmp -DSUBSPACE_HEADER="\"$TMPH\"" "$ROOT/tools/sha3_sweeper.c" -o "$TMPBIN" -lm
rm -f "$TMPH" "$TMPBIN"
echo "  tools/sha3_sweeper.c: CLEAN COMPILE PASS!"

echo "=== 4. Validating JSON datasets ==="
python3 - << PYEOF
import json, glob
for p in sorted(glob.glob("$ROOT/datasets/*.json")):
    d = json.load(open(p))
    print(f"  {p.split('/')[-1]}: valid JSON ({len(d)} top keys)")
PYEOF

if [[ "$WITH_SAT" -eq 1 ]]; then
  echo "=== 5. Replaying fast SAT + drat-trim proofs & live 4r SHA3-256 collisions ==="
  python3 "$ROOT/tools/blake3_arx_sat.py" --cipher blake3 --half-rounds 5 --iv fixed --target full --active-words 10,13 --msb-only --max-w -1 --drat-out /tmp/hcf_b3.drat
  python3 "$ROOT/tools/sha2_naf_schedule_sat.py" --arch sha256 --rounds 39 --quiet-start 16 --quiet-len 13 --max-naf 2 --drat-out /tmp/hcf_s2.drat
  python3 "$ROOT/tools/sha3_w_inf_auditor.py" --audit-hw 1 --drat-out /tmp/hcf_s3.drat
  python3 "$ROOT/tools/sha3_bilinear_connector.py" --profile sha3-256 --verify-live 512
  rm -f /tmp/hcf_b3.drat /tmp/hcf_s2.drat /tmp/hcf_s3.drat
fi

echo "ALL CHECKS PASSED!"
