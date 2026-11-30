#!/usr/bin/env bash
set -euo pipefail
repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
node "$repo/verify.mjs"
node "$repo/compiler/verify_drat.mjs" "$@"
