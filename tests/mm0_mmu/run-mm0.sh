#!/bin/sh

# Usage: ./run-mm0.sh rs|hs|lean|verify pass/TEST
#                                    or fail/TEST
#
# With `rs`, `hs` or `lean`, compile the .mmu file using that compiler, and check
# the result against the .mm0 file using mm0-c. If there is no .mmu file, then only
# elaborate the .mm0 file. `verify` uses the verifier in mm0-hs instead, which
# reads the .mmu file directly.

MM0_RS=${MM0_RS:-mm0-rs}
MM0_HS=${MM0_HS:-mm0-hs}
MM0_LEAN=${MM0_LEAN:-mm0-lean}
MM0_C=${MM0_C:-mm0-c}

base=$2
case $1 in
  rs) compiler=$MM0_RS ;;
  hs) compiler=$MM0_HS ;;
  lean) compiler=$MM0_LEAN ;;
  verify) exec "$MM0_HS" verify "$base.mm0" "$base.mmu" ;;
  *) echo "usage: $0 rs|hs|lean|verify TEST" >&2; exit 2 ;;
esac

if [ -f "$base.mmu" ]; then
  mmb=$(mktemp) || exit 2
  trap 'rm -f "$mmb"' EXIT
  "$compiler" compile "$base.mmu" "$mmb" && "$MM0_C" "$mmb" < "$base.mm0"
else
  "$compiler" compile "$base.mm0"
fi
