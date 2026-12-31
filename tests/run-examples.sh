#!/usr/bin/env bash
# Check that mm0-rs, mm0-hs and mm0-lean agree on the example files: all of them
# have to accept or reject each file, and print the same messages. All compilers
# failing is a warning, since the compilers agree; anything else is a failure.
#
# Usage: ./run-examples.sh [FILE...]
#
# Set MM0_RS, MM0_HS and MM0_LEAN to override the compiler paths, COMPILERS to
# only run some of them (such as "rs hs"), and JOBS to change the number of files
# that are checked at the same time.

set -u

script=$(realpath "$0")
cd "$(dirname "$0")/.." || exit 1
. tests/parity.sh

compile() {
  "$(compiler_path "$1")" compile "$2"
}

# Check one file, and save the results in a directory.
if [ "${1:-}" = --check ]; then
  name=$(basename "$3")
  opts=()
  case "${3#./}" in
    examples/hello_mmc.mm1 | examples/verifier.mm1)
      opts=(--skip "hs=TODO: add support of mmc to haskell") ;;
  esac
  check_parity "${opts[@]}" "$3" any compile "$3" >"$2/$name.txt" || touch "$2/failed"
  exit 0
fi

require_compilers
[ $# -gt 0 ] || set -- examples/*.mm[01]

results=$parity_dir/results
mkdir "$results"
printf '%s\0' "$@" | xargs -0 -P "${JOBS:-4}" -n 1 "$script" --check "$results"
for example in "$@"; do
  cat "$results/$(basename "$example").txt" || exit 1
done
[ ! -e "$results/failed" ]
