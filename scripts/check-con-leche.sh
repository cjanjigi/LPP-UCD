#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 1 ]]; then
  printf 'Usage: %s COMPARATOR_CONFIG\n' "$0" >&2
  exit 2
fi

# Use the external checker from the same toolchain as the export.
toolchain_bin="$(dirname "$(elan which lean)")"
export PATH="$toolchain_bin:$PATH"
if [[ ! -x "$toolchain_bin/con-leche" ]]; then
  printf 'con-leche is missing from the selected Lean toolchain.\n' >&2
  exit 2
fi

config="$(mktemp)"
trap 'rm -f "$config"' EXIT
jq '.external_kernels = {"con-leche": {"command": ["con-leche", "--compare"], "comparer": true}}' \
  "$1" > "$config"

lake comparator --config "$config"
