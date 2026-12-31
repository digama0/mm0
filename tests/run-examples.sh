#!/usr/bin/env bash
# Check that mm0-rs and mm0-hs agree on the example files: both have to accept
# or reject each file, and print the same messages. Both compilers failing is a
# warning, since the compilers agree; anything else is a test failure.
#
# Usage: ./run-examples.sh [FILE...]
#
# Set MM0_RS and MM0_HS to override the compiler paths, and JOBS to change the
# number of files that are checked at the same time.

set -u

script=$(realpath "$0")
cd "$(dirname "$0")/.." || exit 1
. tests/parity.sh

compile() {
  local compiler=$MM0_RS
  if [ "$1" = hs ]; then compiler=$MM0_HS; fi
  "$compiler" compile "$2"
}

# Check one file, and save the results in a directory.
if [ "${1:-}" = --check ]; then
  name=$(basename "$3")
  check_parity "$3" any compile "$3" >"$2/$name.txt" || touch "$2/failed"
  exit 0
fi

require "$MM0_RS" "$MM0_HS"
[ $# -gt 0 ] || set -- examples/*.mm[01]

results=$parity_dir/results
mkdir "$results"
printf '%s\0' "$@" | xargs -0 -P "${JOBS:-4}" -n 1 "$script" --check "$results"
for example in "$@"; do
  cat "$results/$(basename "$example").txt" || exit 1
done
[ ! -e "$results/failed" ]
