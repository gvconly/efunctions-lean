#!/usr/bin/env bash
# Verify the sources, build the whole library and print the axiom audit.
# Usage, from the repository root:   bash tools/build_and_audit.sh
# Writes build_and_audit_report.txt and build_and_audit_full.log in the repository root.
# If the Mathlib build cache is not present yet, it is fetched first with `lake exe cache get`.
set -u
ulimit -n 65536 2>/dev/null
root="$(cd "$(dirname "$0")/.." && pwd)"
report="$root/build_and_audit_report.txt"; full="$root/build_and_audit_full.log"
cd "$root"
{
echo "== $(date)"
echo "== commit: $(git rev-parse HEAD 2>/dev/null || echo 'not a git checkout')"
echo "== toolchain: $(cat lean-toolchain)    $(lake --version 2>&1 | head -1)"
echo; echo "==================== integrity of the sources (SHA256SUMS; only failures are listed)"
sha256sum -c SHA256SUMS 2>&1 | grep -v ": OK$" | head -40
echo "(end of list; $(grep -c . SHA256SUMS) files in the manifest)"
echo; echo "==================== Lean files which are not in the manifest (expected: none)"
for f in ClaudeLean.lean ClaudeLean/*.lean tools/*.lean; do
  grep -q "  $f\$" SHA256SUMS || echo "$f"
done
echo "(end of list)"
echo; echo "==================== statistics"
echo "exponents paper (ClaudeLean/*.lean except EF*): $(ls ClaudeLean/*.lean | grep -vc '/EF') files, $(ls ClaudeLean/*.lean | grep -v '/EF' | xargs cat | wc -l) lines"
echo "E-function paper (ClaudeLean/EF*.lean):          $(ls ClaudeLean/EF*.lean | wc -l) files, $(cat ClaudeLean/EF*.lean | wc -l) lines"
echo; echo "==================== sorry / admit / native_decide / axiom declarations (expected: none)"
grep -n "sorry\|admit\|native_decide\|^axiom \|^ *axiom " ClaudeLean.lean ClaudeLean/*.lean | cut -c1-200 | head -20
echo "(end of list)"
} > "$report" 2>&1
: > "$full"
if [ ! -d .lake/packages/mathlib/.lake/build ]; then
  echo "== lake exe cache get" >> "$full"
  lake exe cache get >> "$full" 2>&1
fi
echo "== lake build" >> "$full"
( time lake build ) >> "$full" 2>&1
{
echo; echo "==================== build: errors (expected: none)"
grep -n "^error" "$full" | cut -c1-300 | head -40
echo "(end of list)"
echo; echo "==================== build: summary"
grep -n "Build completed\|build failed\|Some required" "$full" | head
grep "^real" "$full" | tail -1
echo; echo "==================== axioms and statements (tools/Audit.lean)"
lake env lean tools/Audit.lean 2>&1 | cut -c1-3000
} >> "$report" 2>&1
# no absolute paths of this machine in the report
sed -i "s#$root#.#g; s#$HOME#~#g" "$report"
echo "wrote $report"
grep -n "error:\|Build completed\|build failed\|FAILED" "$report" | cut -c1-200 | head -20
echo "theorems depending only on [propext, Classical.choice, Quot.sound]: $(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$report") (expected: 23)"
