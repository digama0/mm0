#!/bin/sh

# Usage: ./run-mm0-hs.sh pass/TEST
#                     or fail/TEST
MM0_HS=${MM0_HS:-mm0-hs}
"$MM0_HS" verify "$1.mm0" "$1.mmu"
