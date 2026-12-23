set -e -x

export VFVERSION=26.10

# This proof needs VeriFast fixes that are not yet in a released VeriFast (see README.md), so it is not yet
# called from check-verifast-proofs.sh.
#
# The AtomicI128/AtomicU128::from_ptr proofs need a target with 128-bit atomics. On an x86_64 host, run with
#   VFTARGET=aarch64-unknown-linux-gnu bash verify.sh
# after `rustup target add aarch64-unknown-linux-gnu` for the VeriFast Rust toolchain.
TARGET_ARGS=${VFTARGET:+ --target $VFTARGET}

OUT=$(mktemp)
WORK=$(mktemp -d)
trap 'rm -rf "$OUT" "$WORK"' EXIT

# client/after_panic.rs, client/and_or_xor.rs and client/wide.rs use private functions, so they are added to the end of a
# copy of verified/sync/atomic.rs. client/wide_bad.rs has callers of the wider contracts that must be refused (should_fail).
cp -R verified "$WORK/with-client"
cat client/after_panic.rs client/and_or_xor.rs client/wide.rs >> "$WORK/with-client/sync/atomic.rs"
cp -R verified "$WORK/with-bad"
cat client/wide_bad.rs >> "$WORK/with-bad/sync/atomic.rs"

# The program text of a crate, with its macros expanded and without its comments, so without the annotations.
text() { rustup run nightly-2026-09-25 rustc $RUSTC_ARGS --crate-type lib -Zunpretty=expanded "$1/lib.rs"; }

# Everything is checked with debug assertions (and overflow checks, which follow them) on, and again with both off.
# Paths after a panic are checked: there is no -ignore_unwind_paths.
for DEBUG_ASSERTIONS in on off; do
  RUSTC_ARGS="--edition 2021 -C panic=unwind -C debug-assertions=$DEBUG_ASSERTIONS$TARGET_ARGS"

  verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -allow_assume verified/lib.rs > "$OUT" 2>&1 || { cat "$OUT"; false; }
  # A function that loses its contract is skipped without a message, but then fewer statements are verified. If the proof
  # changes, update this number and the one in README.md.
  grep '^0 errors found (705 statements verified)' "$OUT" || { cat "$OUT"; false; }

  # The same with the client. Four of its functions never return, so their ends are dead code (-allow_dead_code).
  verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -allow_assume -allow_dead_code "$WORK/with-client/lib.rs" > "$OUT" 2>&1 || { cat "$OUT"; false; }
  grep '^0 errors found (845 statements verified)' "$OUT" || { cat "$OUT"; false; }

  # Every should_fail line of client/wide_bad.rs has to fail (VeriFast reports one that does not).
  verifast -rustc_args "$RUSTC_ARGS" -skip_specless_fns -allow_assume -allow_dead_code -allow_should_fail "$WORK/with-bad/lib.rs" > "$OUT" 2>&1 || { cat "$OUT"; false; }
  grep '^0 errors found (728 statements verified)' "$OUT" || { cat "$OUT"; false; }

  refinement-checker --rustc-args "$RUSTC_ARGS" original/lib.rs verified/lib.rs > "$OUT" 2>&1 || { cat "$OUT"; false; }
  grep 'No refinement errors found' "$OUT"

  # The refinement checker does not compare what happens while unwinding. So also compare the program text. It must be the
  # same, except that `from_ptr` gives its result a name before it returns it (README.md, "Panics"); undo that first.
  text original > "$WORK/original.txt"
  text verified > "$WORK/verified.txt"
  [ "$(wc -l < "$WORK/original.txt")" -gt 10000 ]
  sed 's/unsafe { let r = &\*ptr\.cast(); r }/unsafe { \&*ptr.cast() }/' "$WORK/verified.txt" > "$WORK/verified-undone.txt"
  diff "$WORK/original.txt" "$WORK/verified-undone.txt"
done

# No function may claim less about panics without a change here: 14 `from_ptr` methods (3 contracts) and 11 helpers never
# panic, and 4 helpers panic only for the orderings named in their contracts.
[ "$(grep -c '^ *//@ on_unwind_ens false;$' verified/sync/atomic.rs)" = 14 ]
[ "$(grep -c '^//@ on_unwind_ens .*_panics(.*) == true;$' verified/sync/atomic.rs)" = 4 ]

# original/sync/atomic.rs is library/core/src/sync/atomic.rs except for 4 rustc_diagnostic_item attribute lines,
# which become doc attributes (README.md, P1). Check that nothing else differs.
LIB=../../../../library/core/src/sync
CHANGED=$(diff original/sync/atomic.rs $LIB/atomic.rs | grep -c '^[<>]' || true)
PREP=$(diff original/sync/atomic.rs $LIB/atomic.rs | grep '^[<>]' | grep -c 'rustc_diagnostic_item' || true)
if [ "$CHANGED" != 8 ] || [ "$PREP" != 8 ]; then
  echo "::error title=Please update verifast-proofs/core/sync/atomic.rs::original/sync/atomic.rs differs from library/core/src/sync/atomic.rs in more than the 4 prepared attribute lines."
  false
fi
diff original/sync/atomic_load_volatile.md $LIB/atomic_load_volatile.md
diff original/sync/atomic_store_volatile.md $LIB/atomic_store_volatile.md

# The only assume statements are the bodies of the 4 trusted lemmas T7a-T7d (README.md).
# VeriFast runs with -allow_assume, which lets every ghost `assume(e);` through, so this check carries weight. It looks for
# every whole-word token `assume` in every file of verified/ (lib.rs too) and client/, wherever it is (code, ghost code or
# a comment) and whatever follows it (spaces, a tab, a line break, a comment). Each line with one is listed, with the
# number of tokens on it, and the list has to be exactly EXPECTED_ASSUME: one token on each of the four T7 lines. So a
# second assume on a T7 line is refused too.
assume_lines() {
  (cd "$1" && find . -name '*.rs' | LC_ALL=C sort | while IFS= read -r F; do
    awk -v f="${F#./}" '{ t = " " $0 " "; n = 0
      while (match(t, /[^_[:alnum:]]assume[^_[:alnum:]]/)) { n++; t = substr(t, RSTART + 7) }
      if (n) { l = $0; sub(/^[[:space:]]+/, "", l); print f ": " n ": " l } }' "$F"
  done)
}
EXPECTED_ASSUME=$(cat <<'EOF'
sync/atomic.rs: 1: { assume(false); } // TRUST T7a
sync/atomic.rs: 1: { assume(false); } // TRUST T7b
sync/atomic.rs: 1: { assume(false); } // TRUST T7c
sync/atomic.rs: 1: { assume(false); } // TRUST T7d
EOF
)
[ "$(assume_lines verified)" = "$EXPECTED_ASSUME" ] || { assume_lines verified; echo "::error::The assume tokens in verified/ are not the four T7 lines (see above)."; false; }
[ "$(assume_lines client)" = "" ] || { assume_lines client; echo "::error::An assume token in client/ (see above)."; false; }
[ "$(grep -c '^{ assume(false); } // TRUST T7[abcd]$' verified/sync/atomic.rs)" = 4 ]
# Self-test: an assume statement with a tab before its `(` has to be noticed.
cp -R verified "$WORK/assume-selftest"
awk '!d && /^ *\/\/@ let / { print "            //@ assume\t(false);"; d = 1 } { print } END { if (!d) exit 1 }' \
  verified/sync/atomic.rs > "$WORK/assume-selftest/sync/atomic.rs"
[ "$(assume_lines "$WORK/assume-selftest")" != "$EXPECTED_ASSUME" ]
echo "ok: the only assume tokens are the four T7 lines (self-test with a tab ok)"
echo "ALL CHECKS PASSED"
