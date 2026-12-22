#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root="$PWD/../prior/vidick-value-port"
out="$PWD/decision-port"
export NATIVE_LEAN_OVERLAY="$out:$PWD/general-law"
python - "$root" <<'PY' > "$out/narrow-list"
import pathlib,re,sys
root=pathlib.Path(sys.argv[1]); seen=set()
def visit(m):
  if m in seen:return
  f=root.joinpath(*m.split('.')).with_suffix('.lean')
  if not f.exists():return
  seen.add(m)
  for k in re.findall(r'^\s*(?:(?:public|meta)\s+)*import\s+(\S+)',f.read_text(),re.M):
    visit(k)
  print(str(f.relative_to(root)))
visit('MIPRE.Foundations.ValueApprox.RE')
visit('VidickGameValueBridge')
PY
temp=$(mktemp -d /tmp/decision-port-light.XXXX)
trap 'rm -rf "$temp"' EXIT
while IFS= read -r f; do
  dst="$out/${f%.lean}.olean"
  test ! -f "$dst" || continue
  mkdir -p "$(dirname "$dst")"
  echo "Building $f"
  if [[ "$f" == MIPRE/Foundations/Games.lean ]]; then
    prefix="$PWD/decision-port-source"
  else
    prefix="$root"
  fi
  localout="$temp/$(basename "$dst")"
  if ! timeout 90s ./lean-joint.sh -M 2900 -DwarningAsError=false -R "$prefix" -o "$localout" "$prefix/$f"; then
    ./serial-strict.sh timeout 120s ./lean-joint.sh -M 6500 -DwarningAsError=false -R "$prefix" -o "$localout" "$prefix/$f"
  fi
  for ext in '' .private .server; do
    if [[ -f "$localout$ext" ]]; then mv "$localout$ext" "$dst$ext"; fi
  done
  for ext in ir ilean; do
    x="${localout%.olean}.$ext"; y="${dst%.olean}.$ext"
    if [[ -f "$x" ]]; then mv "$x" "$y"; fi
  done
done < "$out/narrow-list"
