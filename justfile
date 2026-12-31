# -------------------------
# Tool paths (single source of truth)
# -------------------------
# export MM0_RS := "./mm0-rs/target/release/mm0-rs"
# export MM0_HS := "./mm0-hs/.stack-work/dist/x86_64-linux-nix/ghc-9.10.3/build/mm0-hs/mm0-hs"
# export MM0_LEAN := "./mm0-lean/.lake/build/bin/mm0-lean"
# export MM0_C  := "./mm0-c/mm0-c"

# -------------------------
# Default target
# -------------------------
default: test

# -------------------------
# Rebuild targets
# -------------------------
rebuild-rs:
    @echo "🔧 rebuilding mm0-rs"
    cd ./mm0-rs && cargo build --release

rebuild-hs:
    @echo "🔧 rebuilding mm0-hs"
    cd ./mm0-hs && stack build

rebuild-lean:
    @echo "🔧 rebuilding mm0-lean"
    cd ./mm0-lean && lake build

rebuild-c:
    @echo "🔧 rebuilding mm0-c"
    cd ./mm0-c && ./make.sh

rebuild-all: rebuild-rs rebuild-hs rebuild-lean rebuild-c

# -------------------------
# Tests
# -------------------------
test:
    @echo "🧪 running tests"
    @MM0_RS="{{justfile_directory()}}/mm0-rs/target/release/mm0-rs" \
      MM0_HS="{{justfile_directory()}}/mm0-hs/$(cd mm0-hs && stack path --dist-dir 2>/dev/null)/build/mm0-hs/mm0-hs" \
      MM0_LEAN="{{justfile_directory()}}/mm0-lean/.lake/build/bin/mm0-lean" \
      MM0_C="{{justfile_directory()}}/mm0-c/mm0-c" \
      ./tests/run-tests.sh

test-examples:
    @echo "testing that rs, hs and lean accept the same examples, with the same messages"
    @MM0_RS="{{justfile_directory()}}/mm0-rs/target/release/mm0-rs" \
      MM0_HS="{{justfile_directory()}}/mm0-hs/$(cd mm0-hs && stack path --dist-dir 2>/dev/null)/build/mm0-hs/mm0-hs" \
      MM0_LEAN="{{justfile_directory()}}/mm0-lean/.lake/build/bin/mm0-lean" \
      ./tests/run-examples.sh

# -------------------------
# Examples build
# -------------------------
examples:
    @echo "🏗 building examples"
    ./examples/build.sh

# -------------------------
# Combined
# -------------------------
full: rebuild-all test examples
