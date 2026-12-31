# Running a test with mm0-rs, mm0-hs and mm0-lean, and comparing the results.
# This is sourced by run-tests.sh and run-examples.sh.

MM0_RS=${MM0_RS:-mm0-rs}
MM0_HS=${MM0_HS:-mm0-hs}
MM0_LEAN=${MM0_LEAN:-mm0-lean}
export MM0_RS MM0_HS MM0_LEAN

# The compilers to run. The others are compared with the first one, rs.
COMPILERS=${COMPILERS:-rs hs lean}

escape=$(printf '\033')
red="$escape[0;31m"
green="$escape[0;32m"
yellow="$escape[0;33m"
cyan="$escape[0;36m"
white="$escape[0;97m"
off="$escape[0m"

parity_dir=$(mktemp -d) || exit 2
trap 'rm -rf "$parity_dir"' EXIT

# The executable of a compiler
compiler_path() {
  case $1 in
    rs) echo "$MM0_RS" ;;
    hs) echo "$MM0_HS" ;;
    lean) echo "$MM0_LEAN" ;;
    *) echo "unknown compiler '$1'" >&2; return 1 ;;
  esac
}

require_compilers() {
  local compiler
  for compiler in $COMPILERS; do require "$(compiler_path "$compiler")"; done
}

require() {
  for exe in "$@"; do
    if ! command -v "$exe" >/dev/null 2>&1; then
      echo "❌ required executable '$exe' not found in PATH" >&2
      exit 1
    fi
  done
}

# Files are elaborated in parallel, so the order of the progress messages can
# change from one run to the next. Everything else has to be in the same order.
normalize() {
  grep -aE '^(elab|elabbed) ' "$1" | sort
  grep -avE '^(elab|elabbed) ' "$1"
}

verdict() {
  if [ "$1" -eq 0 ]; then echo "${green}passed${off}"; else echo "${red}failed${off}"; fi
}

# Usage: check_parity [--skip COMPILER[=REASON]]... LABEL EXPECT RUNNER [ARG...]
#
# Runs `RUNNER COMPILER ARG...` for each compiler in COMPILERS (except those
# passed to --skip, which are not executed and are reported with REASON). The
# active compilers must have the same exit status as mm0-rs and print the same
# messages. EXPECT is `pass`, `fail` or `any`. Fails if they disagree, or if
# the result is not the expected one.
check_parity() {
  local -A skip=() pid status
  local -a active=()
  local entry comp reason
  while [ "${1:-}" = --skip ]; do
    entry=$2
    comp=${entry%%=*}
    if [ "$entry" = "$comp" ]; then reason=skipped; else reason=${entry#*=}; fi
    skip[$comp]=$reason
    shift 2
  done

  local label=$1 expect=$2 runner=$3 rs=0 ok=0 icon='✅' note=', same messages'
  local compiler results='' different='' stricter='' laxer=''
  shift 3

  for compiler in $COMPILERS; do
    if [ -n "${skip[$compiler]+x}" ]; then continue; fi
    active+=("$compiler")
    "$runner" "$compiler" "$@" >"$parity_dir/$compiler" 2>&1 &
    pid[$compiler]=$!
  done
  for compiler in $COMPILERS; do
    if [ -n "${skip[$compiler]+x}" ]; then
      results="$results${results:+, }$compiler ${yellow}${skip[$compiler]}${off}"
      continue
    fi
    status[$compiler]=0
    wait "${pid[$compiler]}" || status[$compiler]=$?
    normalize "$parity_dir/$compiler" >"$parity_dir/$compiler.txt"
    results="$results${results:+, }$compiler $(verdict "${status[$compiler]}")"
  done

  rs=${status[rs]}
  for compiler in "${active[@]}"; do
    if [ "${status[$compiler]}" -eq "$rs" ] &&
      cmp -s "$parity_dir/rs.txt" "$parity_dir/$compiler.txt"; then continue; fi
    different="$different $compiler"
    if [ "$rs" -eq 0 ] && [ "${status[$compiler]}" -ne 0 ]; then stricter=1; fi
    if [ "$rs" -ne 0 ] && [ "${status[$compiler]}" -eq 0 ]; then laxer=1; fi
  done

  if [ -n "$different" ]; then
    ok=1 icon='❌' note=", different from rs:$different"
    if [ -n "$laxer" ] && [ -z "$stricter" ]; then icon='🟡'; fi
  elif [ "$expect" = any ] && [ "$rs" -ne 0 ]; then
    # A failure is only suspicious if we don't know that the file should fail
    icon='⚠️ '
  fi
  case $expect in
    pass) [ "$rs" -eq 0 ] || { ok=1 icon='❌' note="$note, should pass"; } ;;
    fail) [ "$rs" -ne 0 ] || { ok=1 icon='❌' note="$note, should fail"; } ;;
  esac

  echo "$icon $label ($results$note)"
  if [ "$ok" -ne 0 ]; then
    echo "---------------------------------------"
    [ -n "$different" ] || cat "$parity_dir/rs"
    for compiler in $different; do
      echo "exit codes: rs ${status[rs]}, $compiler ${status[$compiler]}"
      diff -u --label mm0-rs --label "mm0-$compiler" \
        "$parity_dir/rs.txt" "$parity_dir/$compiler.txt" | head -n 60
    done
    echo "---------------------------------------"
  fi
  return "$ok"
}
