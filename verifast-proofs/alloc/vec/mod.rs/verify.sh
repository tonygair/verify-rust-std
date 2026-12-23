set -e

export VFVERSION=26.10

# Proof of functions of library/alloc/src/vec/mod.rs (Challenge 23).
#
# The crate is a copy of the toolchain's own `alloc` (Rust nightly-2026-09-25, as in VeriFast's
# tests/rust/safe_abstraction/vec/original), in which vec/ and raw_vec/mod.rs are this repository's
# library/alloc/src/vec and library/alloc/src/raw_vec/mod.rs, unchanged. README.md lists the other changes to the copy.
#
# This proof needs the VeriFast named in README.md, so it is not yet called from check-verifast-proofs.sh. Put the
# `bin` directory of that VeriFast on the PATH. TOOLCHAIN is the Rust toolchain that this VeriFast uses.
TOOLCHAIN=${TOOLCHAIN:-nightly-2026-09-25}

cd "$(dirname "$0")"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
stop() { echo "::error::$1"; exit 1; }

# vec/ and raw_vec/mod.rs of original/ and with-directives/ are the library's files.
LIB=../../../../library/alloc/src
for F in vec/cow.rs vec/drain.rs vec/extract_if.rs vec/in_place_collect.rs vec/in_place_drop.rs vec/into_iter.rs \
         vec/is_zero.rs vec/mod.rs vec/partial_eq.rs vec/peek_mut.rs vec/set_len_on_drop.rs vec/spec_extend.rs \
         vec/spec_extend_with.rs vec/spec_from_elem.rs vec/spec_from_iter.rs vec/spec_from_iter_nested.rs \
         vec/splice.rs vec/sve_retain.rs raw_vec/mod.rs; do
  diff "original/$F" "$LIB/$F" || stop "original/$F differs from library/alloc/src/$F: the proof has to be brought up to date with it."
done
[ "$(ls original/vec | wc -l)" = "$(ls "$LIB/vec" | wc -l)" ] || stop "library/alloc/src/vec has other files than original/vec."
echo "ok: original/vec and original/raw_vec/mod.rs are the library's"

# vec/mod.rs uses the attribute `requires` of the crate `safety`. This stand-in does nothing, as the real one without Kani.
rustup run "$TOOLCHAIN" rustc --crate-type proc-macro --out-dir "$TMP" safety-stub/safety.rs
SAFETY=$(ls "$TMP"/libsafety.*)

# What is assumed (README.md, "What is taken on trust"). VeriFast runs with -allow_assume (for assume_correct), which
# also lets every ghost `assume(e);` through, so this check carries weight.
# Two functions with assume_correct: handle_alloc_error (alloc.rs) and TryReserveError::kind (collections/mod.rs).
[ "$(cd verified && grep -rlw assume_correct . | LC_ALL=C sort | tr '\n' ' ')" = "./alloc.rs ./collections/mod.rs " ] \
  && [ "$(grep -row assume_correct verified | wc -l | tr -d ' ')" = 2 ] || stop "The assume_correct functions are not the two that README.md lists."
# Every whole-word token `assume` in verified/, wherever it is (code, ghost code or a comment) and whatever follows it
# (spaces, a tab, a line break, a comment), so that no spelling of an assume statement goes unnoticed. Each line with one
# is listed, with the number of tokens on it, and the list has to be exactly EXPECTED_ASSUME: the library's comments, its
# intrinsics::assume in vec/mod.rs, the safety proofs of the two assume_correct functions, and the bodies of the two
# unproved lemmas of raw_vec/mod.rs (RawVecInner_share_upcast and RawVec_share_upcast).
assume_lines() {
  (cd "$1" && find . -name '*.rs' | LC_ALL=C sort | while IFS= read -r F; do
    awk -v f="${F#./}" '{ t = " " $0 " "; n = 0
      while (match(t, /[^_[:alnum:]]assume[^_[:alnum:]]/)) { n++; t = substr(t, RSTART + 7) }
      if (n) { l = $0; sub(/^[[:space:]]+/, "", l); print f ": " n ": " l } }' "$F"
  done)
}
EXPECTED_ASSUME=$(cat <<'EOF'
alloc.rs: 1: /// cannot assume anything about what the allocator does, other than the documented requirements.
alloc.rs: 1: /// cannot assume anything about what the allocator does, other than the documented requirements.
alloc.rs: 1: /// cannot assume anything about what the allocator does, other than the documented requirements.
alloc.rs: 1: /// function cannot assume anything about what the allocator does, other than the documented
alloc.rs: 1: //@ safety_proof { assume(false); }
collections/mod.rs: 1: //@ safety_proof { assume(false); }
ffi/c_str.rs: 1: // but using `checked_add` allows LLVM to assume that capacity never overflows
io/buffered/bufreader.rs: 1: // it should be safe to assume that remainder fits within an i64 as the alternative
io/read.rs: 1: /// Correspondingly, however, *callers* of this method in unsafe code must not assume
raw_vec/mod.rs: 1: assume(false);
raw_vec/mod.rs: 1: assume(false);
rc.rs: 1: /// would otherwise add a cost to all equality checks on refs. We assume that `Rc`s are used to
rc.rs: 1: // We insert an `assume` here to hint LLVM at an otherwise
rc.rs: 1: // We insert an `assume` here to hint LLVM at an otherwise
sync.rs: 1: /// would otherwise add a cost to all equality checks on refs. We assume that `Arc`s are used to
vec/mod.rs: 1: unsafe { intrinsics::assume(len <= T::MAX_SLICE_LEN) };
EOF
)
[ "$(assume_lines verified)" = "$EXPECTED_ASSUME" ] || { assume_lines verified | diff <(echo "$EXPECTED_ASSUME") -; stop "The assume tokens in verified/ are not those that README.md lists (see the diff above)."; }
# The two `assume(false);` of raw_vec/mod.rs are the bodies of the two unproved lemmas.
[ "$(awk '/^lem (RawVecInner|RawVec)_share_upcast</ { l = 1 } l && /^    assume\(false\);$/ { n++; l = 0 } /^}/ { l = 0 } END { print n + 0 }' verified/raw_vec/mod.rs)" = 2 ] \
  || stop "The assume(false) of raw_vec/mod.rs are not the bodies of RawVecInner_share_upcast and RawVec_share_upcast."
# Self-test: an assume statement with a tab before its `(` has to be noticed.
cp -R verified "$TMP/assume-selftest"
awk '!d && /^ *\/\/@ (open|close) / { print "        //@ assume\t(false);"; d = 1 } { print } END { if (!d) exit 1 }' \
  verified/vec/mod.rs > "$TMP/assume-selftest/vec/mod.rs" || stop "Self-test: no ghost line in vec/mod.rs to put an assume before."
[ "$(assume_lines "$TMP/assume-selftest")" != "$EXPECTED_ASSUME" ] || stop "Self-test: an assume with a tab before ( was not noticed."
echo "ok: two assume_correct functions and the assume tokens that README.md lists (self-test with a tab ok)"

OPTIONS="-skip_specless_fns -ignore_unwind_paths -allow_assume -allow_dead_code"
# Debug assertions on only: RawVec's proof (raw_vec/mod.rs, from VeriFast's tests) takes a fact in the postcondition of
# layout_array from a `debug_assert!`, so it is refused with debug assertions off. See README.md.
for DEBUG in on; do
  RUSTC_ARGS="--edition 2024 --crate-name alloc -C debug-assertions=$DEBUG --extern safety=$SAFETY"
  verifast -rustc_args "$RUSTC_ARGS" $OPTIONS verified/lib.rs > "$TMP/out" 2>&1 || { grep -A5 ': error' "$TMP/out" | head -n 20; stop "VeriFast refuses the proof (debug assertions $DEBUG)."; }
  grep '^0 errors found' "$TMP/out" || stop "VeriFast does not report 0 errors (debug assertions $DEBUG)."
  echo "ok: VeriFast, debug assertions $DEBUG"
done

RUSTC_ARGS="--edition 2024 --crate-name alloc --extern safety=$SAFETY"
refinement-checker --rustc-args "$RUSTC_ARGS" with-directives/lib.rs verified/lib.rs > "$TMP/out" 2>&1 || { head -n 20 "$TMP/out"; stop "verified/ does not refine with-directives/."; }
refinement-checker --rustc-args "$RUSTC_ARGS" --ignore-directives original/lib.rs with-directives/lib.rs > "$TMP/out" 2>&1 || { head -n 20 "$TMP/out"; stop "with-directives/ does not refine original/."; }
echo "ok: refinement checker"
echo "ALL CHECKS PASSED"
