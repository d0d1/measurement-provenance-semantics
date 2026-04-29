# Measurement Provenance Semantics

Lean 4 formalization of token-sensitive semantics for measurement-bearing
expressions and provenance-aware rewrite classification.

The development lives under the `MeasurementProvenanceSemantics` namespace, with
the main entry module at `MeasurementProvenanceSemantics.lean`.

## Quick start

```bash
./scripts/with-local-toolchain.sh lake build
bash scripts/check-token-cancellation.sh
bash scripts/check-background-subtraction.sh
bash scripts/check-blind-comparator.sh
```

## Repository layout

- `MeasurementProvenanceSemantics/` — Lean source files for the formal development
- `MeasurementProvenanceSemantics.lean` — top-level Lean module
- `scripts/` — verification helpers and local automation
- `lakefile.lean` and `lean-toolchain` — Lean package and toolchain configuration

For citation metadata, see `CITATION.cff`.
