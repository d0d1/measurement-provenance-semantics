#!/usr/bin/env bash
set -euo pipefail

# Verifies the shared-background and distinct-background subtraction theorem bundle.

REPO_ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
WITH_LOCAL_TOOLCHAIN="$REPO_ROOT/scripts/with-local-toolchain.sh"

run() {
  printf '+ %s\n' "$*"
  "$@"
}

run "$WITH_LOCAL_TOOLCHAIN" lean --version
run "$WITH_LOCAL_TOOLCHAIN" lake --version
run "$WITH_LOCAL_TOOLCHAIN" lake env lean --version
run "$WITH_LOCAL_TOOLCHAIN" lake build
run "$WITH_LOCAL_TOOLCHAIN" lake env lean MeasurementProvenanceSemantics/CoreTheorems.lean
printf '+ ! grep -R -n -w "sorry" %s\n' "$REPO_ROOT/MeasurementProvenanceSemantics"
if grep -R -n -w "sorry" "$REPO_ROOT/MeasurementProvenanceSemantics"; then
  printf 'Found sorry in MeasurementProvenanceSemantics\n' >&2
  exit 1
fi
