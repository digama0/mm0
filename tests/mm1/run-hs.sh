#!/bin/sh

# Usage: ./run-hs.sh pass/TEST
#                    or fail/TEST

MM0_HS=${MM0_HS:-mm0-hs}
"$MM0_HS" compile "$1.mm1"
