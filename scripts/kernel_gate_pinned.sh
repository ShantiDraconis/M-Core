#!/bin/sh
# Reproduction gate only; does not certify FINAL_ROOT or semantic fidelity.
set -eu
: "${TARGET_SHA:?Set exact target commit}"
root=$(git rev-parse --show-toplevel)
cd "$root"
test "$(git rev-parse HEAD)" = "$TARGET_SHA"
test -z "$(git status --porcelain --untracked-files=no)"
cd atk-kernel
test -f lake-manifest.json
test -f lean-toolchain
out=$(mktemp -d "${TMPDIR:-/tmp}/mcore-kernel.XXXXXXXX")
echo "REPORT_DIR=$out"
printf '%s\n' "$TARGET_SHA" > "$out/source.sha"
sha256sum lake-manifest.json lean-toolchain > "$out/pins.sha256"
check_pins() {
  sha256sum -c "$out/pins.sha256"
  test "$(git rev-parse HEAD)" = "$TARGET_SHA"
  test -z "$(git status --porcelain --untracked-files=no)"
}
lean --version > "$out/toolchain.log" 2>&1
lake exe cache get > "$out/cache.log" 2>&1
check_pins
if lake build > "$out/build.log" 2>&1; then
  tail -60 "$out/build.log"
else
  tail -60 "$out/build.log"
  exit 1
fi
check_pins
for f in ATK/Terminal/RH.lean ATK/MordellWeilGeral.lean ATK/BSDUniversalCoefficientBound.lean; do
  test -f "$f"
  name=$(basename "$f" .lean)
  lake env lean "$f" > "$out/$name.log" 2>&1
  check_pins
done
printf '%s\n' REPRODUCTION_BUILD_PASSED > "$out/status"
echo "Build passed; exact theorem types and transitive axioms still require review."
