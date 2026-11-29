#!/usr/bin/env bash
# Run in the registered mathlib environment with Lean 4.33.1 and mathlib
# 0df444a360eaa60ab8c11dca51a86af692955474 on LEAN_PATH. This script
# starts from an empty build and checks every non-mathlib import by name.
set -euo pipefail
srcdir=$(cd "$(dirname "$0")" && pwd)
workdir=$(mktemp -d)
trap 'rm -rf "$workdir"' EXIT
cd "$srcdir"
sha256sum -c aligned-bound.sha256
while read -r digest src; do
  mkdir -p "$workdir/$(dirname "$src")"
  cp "$src" "$workdir/$src"
done < aligned-bound.sha256
cd "$workdir"
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
while read -r digest src; do
  module=${src%.lean}
  lean -o "$module.olean" "$src"
  leanchecker "${module//\//.}"
  echo "Verified $module"
done < "$srcdir/aligned-bound.sha256"
