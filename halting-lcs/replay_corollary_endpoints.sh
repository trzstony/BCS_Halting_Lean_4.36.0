#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
exec python3 replay_corollary_endpoints.py "$@"
