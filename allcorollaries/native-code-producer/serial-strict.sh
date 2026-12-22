#!/usr/bin/env bash
# Serialize memory-heavy Lean imports, but admit queued invocations in
# approximate arrival order rather than having each one race for flock.
set -euo pipefail
export LC_ALL=C
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
queue="$here/.lean-strict.queue"
mkdir -p "$queue"
ticket="$(mktemp "$queue/$(date +%s%N).XXXXXXXX")"
trap 'rm -f "$ticket"' EXIT
exec 9>"$here/.lean-strict.lock"
while :; do
  touch "$ticket"
  # A reset can terminate a waiting process without running its trap.
  find "$queue" -maxdepth 1 -type f ! -newermt '45 seconds ago' -delete
  first=
  for f in "$queue"/*; do
    if [[ -f "$f" ]]; then first="$f"; break; fi
  done
  if [[ "$first" == "$ticket" ]] && flock -n 9; then break; fi
  sleep 1
done
rm -f "$ticket"
{ printf '%s' "$(date -u +%FT%TZ)"; printf ' %q' "$@"; } >"$here/.lean-strict.active"
printf '\n' >>"$here/.lean-strict.active"
trap 'rm -f "$here/.lean-strict.active"' EXIT
"$@"
