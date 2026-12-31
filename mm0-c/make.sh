#! /bin/sh

# This does profile guided optimization using peano.mmb.
# You can also just compile with "gcc main.c -o mm0-c" for the simple version.

set -e

cd "$(dirname "$0")"

MM0_RS=${MM0_RS:-mm0-rs}
PEANO_MMB=../examples/peano.mmb

if [ ! -f "$PEANO_MMB" ]; then
  "$MM0_RS" compile -W ../examples/peano.mm1 "$PEANO_MMB"
fi

gcc main.c -O2 -Wall -fprofile-generate -o mm0-c
./mm0-c "$PEANO_MMB" < ../examples/peano.mm0
gcc main.c -O2 -Wall -fprofile-use -o mm0-c
rm -f mm0-c-main.gcda main.gcda
