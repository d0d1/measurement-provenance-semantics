#!/usr/bin/env bash
set -euo pipefail

# Verifies the provenance-blind comparator layer and its theorem package.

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
run "$WITH_LOCAL_TOOLCHAIN" lake env lean MeasurementProvenanceSemantics/BlindComparator.lean
run "$WITH_LOCAL_TOOLCHAIN" lake env lean MeasurementProvenanceSemantics/BlindComparatorTheorems.lean
printf '+ ! grep -n -w "sorry" %s\n' "$REPO_ROOT/MeasurementProvenanceSemantics/BlindComparator.lean" "$REPO_ROOT/MeasurementProvenanceSemantics/BlindComparatorTheorems.lean"
if grep -n -w "sorry" "$REPO_ROOT/MeasurementProvenanceSemantics/BlindComparator.lean" "$REPO_ROOT/MeasurementProvenanceSemantics/BlindComparatorTheorems.lean"; then
  printf 'Found sorry in blind comparator files\n' >&2
  exit 1
fi
