#! /bin/sh
# This does profile guided optimization using peano.mmb, and also emits the
# generated assembly with gcc cruft removed.
# You can also just compile with "gcc main.c" for the simple version.

set -e

cd "$(dirname "$0")"

MM0_RS=${MM0_RS:-mm0-rs}
PEANO_MMB=../examples/peano.mmb

if [ ! -f "$PEANO_MMB" ]; then
  "$MM0_RS" compile -W ../examples/peano.mm1 "$PEANO_MMB"
fi

gcc main.c -O2 -Wall -fprofile-generate -D BARE
./a.out "$PEANO_MMB" < ../examples/peano.mm0
gcc main.c -O2 -Wall -fprofile-use -D BARE -fno-asynchronous-unwind-tables \
   -fomit-frame-pointer -fno-stack-protector
rm -f a-main.gcda main.gcda a.out-main.gcda
