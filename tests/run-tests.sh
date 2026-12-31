#!/usr/bin/env bash
# Runs all tests. You need mm0-rs, mm0-hs, mm0-lean and mm0-c to be on your path,
# or set MM0_RS, MM0_HS, MM0_LEAN and MM0_C.
#
# Tests of the compilers are run with mm0-rs, mm0-hs and mm0-lean, which have to
# print the same messages as well as have the expected result. Set COMPILERS to
# only run some of them (such as "rs hs"). See parity.sh.
#
# The x86 spec suite additionally wants python3, objdump and a C compiler, and
# will use qemu-x86_64 as a second runtime oracle if it is installed. It is run
# without STRICT here, so a missing emulator degrades to the native oracle
# instead of failing; CI sets STRICT=1 to require both.

set -euo pipefail

cd "$(dirname "$0")" || exit 1

. ./parity.sh

# set to 1 if any test fails
exit_code=0

# Usage: run_test CMD PREFIX TEST EXT EXPECTED-CODES
#
# Runs a test that involves a single program.
run_test() {
  local cmd=$1 label="$2${3%/*}/${white}${3##*/}${off}.$4" expect=$5 output status=0
  output=$($cmd "$3" 2>&1) || status=$?
  case " $expect " in
    *" $status "*)
      if [ "$status" -eq 0 ]; then echo "✅ $label (${green}passed${off})"
      else echo "✅ $label (${red}failed${off})"; fi ;;
    *)
      echo "❌ $label (exit code $status)"
      echo "---------------------------------------"
      echo "$output"
      echo "---------------------------------------"
      exit_code=1 ;;
  esac
}

# Usage: run_all RUNNER PREFIX GROUP EXT EXPECT
#
# Runs all of the tests in a directory with every compiler.
run_all() {
  local test
  for test in "$3"/*."$4"; do
    [ -e "$test" ] || continue
    test=${test%.*}
    check_parity "$2$3/${white}${test##*/}${off}.$4" "$5" "$1" "$test" || exit_code=1
  done
  echo
}

print_section() {
  echo "${cyan}--- $1 ---${off}"
}

require_compilers
require "$MM0_RS" "$MM0_HS" "${MM0_C:-mm0-c}"

# --- mm0_mmu section ---
if [ -d mm0_mmu ]; then
  cd mm0_mmu

  print_section "mm0_mmu: pass"
  run_all ./run-mm0.sh mm0_mmu/ pass mm0 pass

  print_section "mm0_mmu: fail"
  run_all ./run-mm0.sh mm0_mmu/ fail mm0 fail

  print_section "mm0_mmu: run"
  run_all ./run-mm0.sh mm0_mmu/ run mm0 any

  print_section "mm0_mmu: verify (mm0-hs verifier)"
  for test in pass/*.mmu; do
    run_test "./run-mm0.sh verify" mm0_mmu/ "${test%.*}" mmu 0
  done
  for test in fail/*.mmu; do
    run_test "./run-mm0.sh verify" mm0_mmu/ "${test%.*}" mmu "1 2 255"
  done
  echo

  cd ..
fi

# --- mm1 section ---
if [ -d mm1 ]; then
  cd mm1

  print_section "mm1: pass"
  run_all ./run.sh mm1/ pass mm1 pass

  print_section "mm1: fail"
  run_all ./run.sh mm1/ fail mm1 fail

  cd ..
fi

# --- mmb section ---
if [ -d mmb ]; then
  cd mmb

  print_section "mmb: run (mm0-c)"
  for test in run/*.mmb; do
    [ -e "$test" ] || continue
    run_test ./run.sh mmb/ "${test%.*}" mmb "0 1 2 3 4 255"
  done
  echo

  cd ..
fi

# --- LSP section ---
if [ -d lsp ]; then
  print_section "lsp: all implementations with a language server"
  python3 ./lsp/run.py || exit_code=1
  echo
fi

cd spec-x86
TERSE=1 ./run.sh || exit_code=1
echo
cd ..

cd spec-x86/os
TERSE=1 ./run.sh || exit_code=1
echo
cd ../..

exit $exit_code
