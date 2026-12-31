#!/bin/sh

# Usage: ./run.sh pass/TEST
#              or fail/TEST

MM0_RS=${MM0_RS:-mm0-rs}
"$MM0_RS" compile "$1.mm1"
