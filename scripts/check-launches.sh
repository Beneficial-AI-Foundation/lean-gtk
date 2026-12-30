#!/usr/bin/env bash
# Guard (review/audit.md, finding 18): which launches each PRIMARY statement mentions is as in docs/launches.tsv.
# Needs an up-to-date `lake build`; it never builds. `--update` writes the table instead of comparing with it.
# Review a changed row before it is committed: a statement that now mentions fewer launches may cover fewer runs.
set -euo pipefail
cd "$(dirname "$0")/.."
export LC_ALL=C

echo "check-launches: this shows which launches a statement MENTIONS, not which it COVERS"

table=docs/launches.tsv
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# The scan reads .olean files; stale ones would give a wrong answer.
if ! lake build --no-build >"$tmp/build.log" 2>&1; then
  cat "$tmp/build.log" >&2
  echo "error: the build is not up to date; run 'lake build' first" >&2
  exit 1
fi

lake env lean --run scripts/launches.lean >"$tmp/scan.txt"
{ printf 'statement\tlaunches\n'; tr -d '\r' <"$tmp/scan.txt" | sort; } >"$tmp/now.tsv"

if [ "${1:-}" = --update ]; then
  cp "$tmp/now.tsv" "$table"
  echo "check-launches: wrote $table"
  exit 0
fi

# same FILE: is FILE the table that the statements give?
same() { diff -u --label "$1" "$1" --label statements "$tmp/now.tsv"; }

# Control: a table with one row missing, and one with one row changed, must be refused.
sed '2d' "$tmp/now.tsv" >"$tmp/missing.tsv"
sed '2s/$/ planted/' "$tmp/now.tsv" >"$tmp/changed.tsv"
for planted in missing changed; do
  if same "$tmp/$planted.tsv" >/dev/null; then
    echo "error: the control failed: a table with a $planted row passes" >&2
    exit 1
  fi
done

if ! same "$table" >&2; then
  echo "error: $table differs from the statements; read the rows, then run scripts/check-launches.sh --update" >&2
  exit 1
fi
echo "check-launches: $(($(wc -l <"$table") - 1)) statements as in $table, both controls refused"
