# Running a test with both mm0-rs and mm0-hs, and comparing the results.
# This is sourced by run-tests.sh and run-examples.sh.

MM0_RS=${MM0_RS:-mm0-rs}
MM0_HS=${MM0_HS:-mm0-hs}
export MM0_RS MM0_HS

escape=$(printf '\033')
red="$escape[0;31m"
green="$escape[0;32m"
cyan="$escape[0;36m"
white="$escape[0;97m"
off="$escape[0m"

parity_dir=$(mktemp -d) || exit 2
trap 'rm -rf "$parity_dir"' EXIT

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

# Usage: check_parity LABEL EXPECT RUNNER [ARG...]
#
# Runs `RUNNER rs ARG...` and `RUNNER hs ARG...`, which must have the same exit
# status and print the same messages. EXPECT is `pass`, `fail` or `any`.
# Fails if they disagree, or if the result is not the expected one.
check_parity() {
  local label=$1 expect=$2 runner=$3 rs=0 hs=0 icon='✅' note='' ok=0
  shift 3

  "$runner" rs "$@" >"$parity_dir/rs" 2>&1 &
  "$runner" hs "$@" >"$parity_dir/hs" 2>&1 || hs=$?
  wait $! || rs=$?
  normalize "$parity_dir/rs" >"$parity_dir/rs.txt"
  normalize "$parity_dir/hs" >"$parity_dir/hs.txt"

  # A failure is only suspicious if we don't know that the file should fail
  if [ "$expect" = any ] && [ "$rs" -ne 0 ] && [ "$hs" -ne 0 ]; then icon='⚠️ '; fi
  if [ "$rs" -eq 0 ] && [ "$hs" -ne 0 ]; then
    icon='❌' ok=1
  elif [ "$rs" -ne 0 ] && [ "$hs" -eq 0 ]; then
    icon='🟡' ok=1
  elif [ "$rs" -ne "$hs" ]; then
    icon='❌' ok=1 note=", exit codes $rs and $hs"
  elif ! cmp -s "$parity_dir/rs.txt" "$parity_dir/hs.txt"; then
    icon='❌' ok=1 note=', different messages'
  else
    note=', same messages'
  fi
  case $expect in
    pass) [ "$rs" -eq 0 ] || { ok=1 icon='❌' note="$note, should pass"; } ;;
    fail) [ "$rs" -ne 0 ] || { ok=1 icon='❌' note="$note, should fail"; } ;;
  esac

  echo "$icon $label (rs $(verdict "$rs"), hs $(verdict "$hs")$note)"
  if [ "$ok" -ne 0 ]; then
    echo "---------------------------------------"
    if cmp -s "$parity_dir/rs.txt" "$parity_dir/hs.txt"; then
      cat "$parity_dir/rs"
    else
      diff -u --label mm0-rs --label mm0-hs "$parity_dir/rs.txt" "$parity_dir/hs.txt" | head -n 60
    fi
    echo "---------------------------------------"
  fi
  return "$ok"
}
