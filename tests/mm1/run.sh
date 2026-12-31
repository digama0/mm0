#!/bin/sh

# Usage: ./run.sh rs|hs pass/TEST
#                    or fail/TEST

case $1 in
  rs) exec "${MM0_RS:-mm0-rs}" compile "$2.mm1" ;;
  hs) exec "${MM0_HS:-mm0-hs}" compile "$2.mm1" ;;
  *) echo "usage: $0 rs|hs TEST" >&2; exit 2 ;;
esac
