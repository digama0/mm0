#!/bin/sh

# Usage: ./run-mm0-rs.sh pass/TEST
#                     or fail/TEST

MM0_RS=${MM0_RS:-mm0-rs}
MM0_C=${MM0_C:-mm0-c}
base=${1%.*}
if [ -f "$base.mmu" ]; then
  "$MM0_RS" compile "$base.mmu" "$base.mmb" && "$MM0_C" "$base.mmb" < "$base.mm0"
else
  "$MM0_RS" compile "$base.mm0"
fi
