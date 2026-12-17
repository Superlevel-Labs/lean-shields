#!/usr/bin/env bash
# The checks of this tree that its CI runs, in one command, from the repository root:
#
#   bash tools/public_check.sh              both jobs
#   bash tools/public_check.sh lean         needs `lake` and `lean` 4.34.1 on PATH
#   bash tools/public_check.sh python       needs pytest; set PYTHON to the interpreter that has it
#   bash tools/public_check.sh --regenerate rewrites the three files that PROVENANCE.json marks as
#                                           generated. Nothing here rewrites PROVENANCE.json: if
#                                           one of the three changes, its sha256 there is stale,
#                                           and the first step of the python job then fails
#
# The steps are the private repository's CI steps for the files this tree holds, in its order,
# and two written for this tree: tools/check_library_syntax.py in the lean job and
# tools/check_provenance.py in the python job.
# The job stops at its first failing step and prints a JOB RESULT line either way.
set -uo pipefail
PYTHON=${PYTHON:-python3}
export PYTHON
export RUNNER_TEMP=${RUNNER_TEMP:-$(mktemp -d)}
STEP_N=0
JOB_T0=$(date +%s)

step() {
  STEP_N=$((STEP_N + 1))
  local name=$1 body t0
  body=$(cat)
  t0=$(date +%s)
  echo "=== STEP $STEP_N: $name"
  if bash --noprofile --norc -eo pipefail -c "$body"; then
    echo "--- ok: step $STEP_N ($(($(date +%s) - t0)) s)"
  else
    echo "--- FAILED: step $STEP_N: $name ($(($(date +%s) - t0)) s)"
    echo "JOB RESULT: failure at step $STEP_N ($name) after $(($(date +%s) - JOB_T0)) s"
    exit 1
  fi
}

regenerate() {
  step "Write tools/AxiomReport.lean from lakefile.toml and docs/headlines.toml" <<'EOF'
python3 -I -B tools/gen_axiom_report.py
EOF
  step "Lean build (lake build --wfail)" <<'EOF'
lake build --wfail
EOF
  step "Write the axiom report's fixture" <<'EOF'
mkdir -p python/tests/fixtures/metrics
lake env lean tools/AxiomReport.lean > python/tests/fixtures/metrics/axiom_report.out
EOF
  step "Write docs/metrics.md from the fixture" <<'EOF'
python3 -I -B tools/gen_metrics.py python/tests/fixtures/metrics/axiom_report.out
EOF
}

lean_job() {
  step "Root lean-toolchain is exactly leanprover/lean4:v4.34.1, and the Lean on PATH is that release" <<'EOF'
printf 'leanprover/lean4:v4.34.1\n' | cmp - lean-toolchain
lean --version | grep -q 'version 4.34.1, .*commit 5045d0056413266e57c625dcd7c365b10e377c52'
EOF
  step "LeanLint builds (Lean's own parser as a fact extractor; admit.py uses it)" <<'EOF'
cmp lean-toolchain tools/leanlint/lean-toolchain
test ! -e tools/leanlint/lakefile.lean
lake -d tools/leanlint build --wfail
EOF
  step "No library module and no LeanLint file declares a notation or holds an effect command (check_library_syntax.py)" <<'EOF'
python3 -I -B tools/check_library_syntax.py
EOF
  step "Lean build (lake build --wfail)" <<'EOF'
lake build --wfail
EOF
  step "Pilot: admission check on its fixtures and on every committed variant (admit.py)" <<'EOF'
python3 -I -B tools/variants/admit.py --self-test
python3 -I -B tools/variants/admit.py --accepted
EOF
  step "Pilot: the gsai-01 acceptance harness elaborates for every accepted variant" <<'EOF'
lake env lean -DwarningAsError=true tools/variants/Gsai01Harness.lean
EOF
  step "Pilot: the fusion-01 acceptance harness elaborates for every accepted variant" <<'EOF'
lake env lean -DwarningAsError=true tools/variants/Fusion01Harness.lean
EOF
  step "Pilot: calibration and metrics.json match Lean's exports, the log and the receipts (metrics.py --check)" <<'EOF'
lake env lean --run tools/variants/H1Export.lean > "$RUNNER_TEMP/variants-h1.jsonl" || { head -c 4000 "$RUNNER_TEMP/variants-h1.jsonl"; exit 1; }
lake env lean --run tools/variants/H1ExportFusion01.lean > "$RUNNER_TEMP/variants-h1-fusion01.jsonl" || { head -c 4000 "$RUNNER_TEMP/variants-h1-fusion01.jsonl"; exit 1; }
cat "$RUNNER_TEMP/variants-h1-fusion01.jsonl" >> "$RUNNER_TEMP/variants-h1.jsonl"
lake env lean --run tools/variants/VariantTerms.lean $(python3 -I -B tools/variants/metrics.py modules) > "$RUNNER_TEMP/variants-terms.txt" || { head -c 4000 "$RUNNER_TEMP/variants-terms.txt"; exit 1; }
python3 -I -B tools/variants/metrics.py calibrate --check --terms "$RUNNER_TEMP/variants-terms.txt"
python3 -I -B tools/variants/metrics.py --check --h1 "$RUNNER_TEMP/variants-h1.jsonl" --terms "$RUNNER_TEMP/variants-terms.txt"
lake env lean --run tools/variants/MonitorExport.lean > "$RUNNER_TEMP/variants-monitors.jsonl" || { head -c 4000 "$RUNNER_TEMP/variants-monitors.jsonl"; exit 1; }
cmp "$RUNNER_TEMP/variants-monitors.jsonl" tools/variants/monitors/gsai01.jsonl
EOF
  step "The two cases' differential grids, from the cut-down exporters (the next step's exporters read them)" <<'EOF'
lake env lean --run tools/DiffExport.lean > "$RUNNER_TEMP/grids.jsonl" || { head -c 4000 "$RUNNER_TEMP/grids.jsonl"; exit 1; }
lake env lean --run tools/DiffExportGsaiFusion.lean > "$RUNNER_TEMP/part.jsonl" || { head -c 4000 "$RUNNER_TEMP/part.jsonl"; exit 1; }
cat "$RUNNER_TEMP/part.jsonl" >> "$RUNNER_TEMP/grids.jsonl"
wc -l "$RUNNER_TEMP/grids.jsonl"
EOF
  step "Pilot: Python renderings admitted on their syntax and compared with Lean (pyadmit.py, render_check.py)" <<'EOF'
python3 -I -B tools/variants/pyadmit.py --self-test
lake env lean --run tools/variants/DiffExportVariants.lean "$RUNNER_TEMP/grids.jsonl" > "$RUNNER_TEMP/variants-diff.jsonl" || { head -c 4000 "$RUNNER_TEMP/variants-diff.jsonl"; exit 1; }
lake env lean --run tools/variants/DiffExportVariantsFusion01.lean "$RUNNER_TEMP/grids.jsonl" > "$RUNNER_TEMP/variants-diff-fusion01.jsonl" || { head -c 4000 "$RUNNER_TEMP/variants-diff-fusion01.jsonl"; exit 1; }
cat "$RUNNER_TEMP/variants-diff-fusion01.jsonl" >> "$RUNNER_TEMP/variants-diff.jsonl"
python3 -I -B tools/variants/render_check.py --self-test --diff "$RUNNER_TEMP/variants-diff.jsonl" --h1 "$RUNNER_TEMP/variants-h1.jsonl"
python3 -I -B tools/variants/render_check.py --check --diff "$RUNNER_TEMP/variants-diff.jsonl"
EOF
  step "Pilot: the mutants of the renderings and H3 are what h3.json says (mutate.py --check)" <<'EOF'
python3 -I -B tools/variants/mutate.py --check --diff "$RUNNER_TEMP/variants-diff.jsonl"
EOF
  step "Decided certificates' elaborated terms match their certificate.json (cert_to_lean.py --check-terms)" <<'EOF'
python3 -I -B tools/cert_to_lean.py --check-terms
EOF
  step "Reordered, unsafe and one-cell-changed certificates fail Lean's check (cert_to_lean.py --self-test)" <<'EOF'
python3 -I -B tools/cert_to_lean.py --self-test
EOF
  step "Axiom report (fails on sorryAx, native_decide axioms, custom axioms)" <<'EOF'
lake env lean tools/AxiomReport.lean > "$RUNNER_TEMP/axiom-report.out"
tail -4 "$RUNNER_TEMP/axiom-report.out"
EOF
  step "docs/metrics.md matches the axiom report" <<'EOF'
python3 -I -B tools/gen_metrics.py "$RUNNER_TEMP/axiom-report.out" --check
EOF
  step "The axiom report matches its committed fixture byte for byte" <<'EOF'
cmp "$RUNNER_TEMP/axiom-report.out" python/tests/fixtures/metrics/axiom_report.out
EOF
  step "Kernel replay of every module (leanchecker)" <<'EOF'
modules=$(grep '^import ' tools/AxiomReport.lean | grep -v '^import Lean$' | sed 's/^import //')
test -n "$modules"
lake env leanchecker $modules
EOF
}

python_job() {
  step "Every file is the one PROVENANCE.json lists, and no other is here (check_provenance.py)" <<'EOF'
$PYTHON -I -B tools/check_provenance.py
EOF
  step "Axiom report import list matches lakefile.toml" <<'EOF'
$PYTHON -I -B tools/gen_axiom_report.py --check
EOF
  step "Generated Lean certificates match their certificate.json" <<'EOF'
$PYTHON -I -B tools/cert_to_lean.py --check
EOF
  step "Generated FormalVariants registry and harness match the receipts (emit.py --check)" <<'EOF'
$PYTHON -I -B tools/variants/emit.py --check
EOF
  step "Tests" <<'EOF'
$PYTHON -B -m pytest -q -rs python/tests
EOF
}

case "${1:-all}" in
  --regenerate) regenerate ;;
  lean) lean_job ;;
  python) python_job ;;
  all) lean_job; python_job ;;
  *) echo "usage: bash tools/public_check.sh [lean|python|--regenerate]" >&2; exit 2 ;;
esac
echo "JOB RESULT: success, $STEP_N steps in $(($(date +%s) - JOB_T0)) s"
