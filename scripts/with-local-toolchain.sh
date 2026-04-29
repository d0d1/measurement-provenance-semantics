#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
export ELAN_HOME="$REPO_ROOT/.tooling/elan"
export PATH="$ELAN_HOME/bin:$PATH"

if [[ $# -eq 0 ]]; then
  cat >&2 <<'EOF'
Usage:
  scripts/with-local-toolchain.sh <command> [args...]

Examples:
  scripts/with-local-toolchain.sh lake --version
  scripts/with-local-toolchain.sh lake build
  scripts/with-local-toolchain.sh lean --version
EOF
  exit 64
fi

exec "$@"
