# Proof of functions of `Vec` (Challenge 23), with VeriFast

A partial solution of Challenge 23: 6 of its 36 functions (`set_len`, `from_nonnull_in` = `from_parts_in`,
`truncate`, `swap_remove`, `remove`, and `from_raw_parts_in` as the raw-pointer twin of `from_parts_in`), plus the
functions they call: `as_mut_ptr`, `as_ptr`, `len` and `try_remove`. Debug assertions on (see Limits). CI:
`.github/workflows/verifast-challenge-23.yml` builds the VeriFast below with `build-verifast.sh` and runs `verify.sh`
(VeriFast: 0 errors, 2470 statements, a number that `verify.sh` checks) and `../mod.rs-negative/verify.sh` (33
mutants, each refused in the function or lemma it changes).

## What is verified

| Function | Contract |
|---|---|
| `Vec::truncate` | Safe, so its contract is checked against the one that Rust's types give (a `safety_proof`). Functionally: if `len >= length` nothing changes; otherwise the caller gives the elements `len..length` (owned), and gets back the vector with length `len` and that part of the buffer uninitialized (the elements are dropped) |
| `Vec::as_mut_ptr` | Safe (`safety_proof`); returns the buffer's pointer, the vector unchanged |
| `Vec::set_len` | `*self` is a vector (buffer, length), `new_len <= capacity`, and the first `new_len` elements are initialized (`array_at_lft` of `new_len` values, each owned as a `T`) with the rest of the buffer uninitialized memory; after, the same buffer with length `new_len`, and the same elements |
| `Vec::from_parts_in` (the challenge's `from_nonnull_in`) | the safety conditions of its documentation: an allocator, an aligned pointer, and unless the buffer has no bytes, a block of that allocator of the layout of `capacity` elements; `length <= capacity`; the first `length` elements initialized and owned as `T`, the rest of the buffer uninitialized memory. After: the RawVec of that buffer, `len == length`, `length <= capacity_` (that is, the body of the predicate `Vec`, which a caller closes), and the same elements |
| `Vec::from_raw_parts_in` (not in the challenge's list; the same with a raw pointer) | as `from_parts_in`, with `ptr != 0` |
| `Vec::swap_remove` | Safe (`safety_proof`). The vector (its predicate, the `length` elements owned, the rest of the buffer uninitialized); if `index >= length` it panics (`ens false`); otherwise the result is the element at `index`, owned, the vector has length `length - 1`, and its elements are exactly the old ones with the last one moved to `index` (or with the last one gone, if `index` was the last) |
| `Vec::remove` | Safe (`safety_proof`). As `swap_remove`, but the elements after `index` move down by one: the new elements are exactly `take(index) ++ drop(index + 1)` of the old ones |
| `Vec::try_remove` (which `remove` calls) | Safe (`safety_proof`). If `index >= length`, `None` and nothing changes; otherwise `Some` of the element at `index`, owned, and the elements as for `remove` |
| `Vec::len` | Safe (`safety_proof`, from the sharing predicate below). A fraction of the field `len`, and `len <= MAX_SLICE_LEN` (what its body tells the optimizer with `intrinsics::assume`, whose precondition VeriFast checks); returns `len` |
| `Vec::as_ptr` | Safe (`safety_proof`). The vector shared; returns the buffer's pointer |

The predicate `Vec` itself says nothing about the elements; the contracts of the unsafe functions carry them as
separate chunks. The ownership predicate `<Vec<T, A>>.own` (the buffer, the first `len` elements owned, the rest
uninitialized), used by the safe functions, is defined from them, with `Vec_own_mono` and `Vec_send` proved. The bound `length <= capacity` is stated, and is also implied
by the chunk of the uninitialized rest, whose size `capacity - length` is a `usize`: deleting only the bound still
verifies, deleting the bound and that chunk is refused (mutant `*-req-no-len-bound`).

The sharing predicate `<Vec<T, A>>.share` (for `&Vec`) holds RawVec's sharing predicate, `0 <= len <= capacity`, and a
fractured borrow of the field `len` and the padding; it says nothing about the elements. Every obligation VeriFast
generates for it is proved: `Vec_share_mono`, `Vec_share_full`, `init_ref_Vec`, `Vec_sync` and `Vec_share_upcast`.
`RawVecInner_share_upcast` and `RawVec_share_upcast`, which `Vec_share_upcast` needs, are proved too (they were
assumed before), with the two new trusted items below. No `assume` is left in `verified/raw_vec/mod.rs`.

The bodies are the library's. `verify.sh` checks this: `original/vec` and `original/raw_vec/mod.rs` are
`library/alloc/src/vec` and `library/alloc/src/raw_vec/mod.rs`, and the refinement checker shows that `verified/`
refines `original/` (through `with-directives/`). `verify.sh` does not compare the text of `verified/` with
`original/`; the refinement checker compares the code. The differences in `vec/mod.rs` are of layout (a `{` on its own
line after a contract), `let r = self.buf.ptr(); r` in `as_ptr` and `as_mut_ptr` (for the ghost code after the
call), and in `remove` the arm `None => assert_failed(index, self.len())` written as a block, to hold the ghost code
of the shared borrow that `self.len()` needs; RawVec's proof differs as in VeriFast's tests.

## The crate

VeriFast needs the crate in which `Vec` is defined, so the proof crate is a copy of the whole `alloc` of the Rust
toolchain that VeriFast uses (nightly-2026-09-25, as in VeriFast's `tests/rust/safe_abstraction/vec/original`), with
`vec/` and `raw_vec/mod.rs` replaced by this repository's. Changes to the rest of that copy, in `original/`:
- `lib.rs` registers the tool `lint` (`#![feature(register_tool)]`, `#![register_tool(lint)]`), which this
  repository's `vec/mod.rs` uses, as this repository's `library/alloc/src/lib.rs` does.
- `alloc.rs`, `boxed.rs`, `rc.rs`, `sync.rs`: `since = "CURRENT_RUSTC_VERSION"` becomes `since = "1.100.0"` in the
  stability attributes of the feature `allocator_api`, because this repository's `vec/mod.rs` names `1.100.0`.

`verified/raw_vec/mod.rs` is the proof of RawVec from VeriFast's tests (the one that this VeriFast's own test suite
checks), with two changes: `current_memory` returns `self.ptr` as the library does, and `into_box` has no contract
(the library's body), because its contract needs a model of `Box` that is not proved.

## What is taken on trust

- VeriFast's specifications in `bin/rust` (as for every VeriFast proof here).
- In `verified/alloc.rs` and `verified/collections/mod.rs`: the contracts of `handle_alloc_error` and
  `TryReserveError::kind`, copied from VeriFast's `bin/rust/std/lib.rsspec` (where they are the contracts of the same
  functions of the toolchain's `alloc`), with `assume_correct`. RawVec's `handle_error` calls them.
- In `verified/vec/mod.rs`: the nested functions `assert_failed` of `swap_remove` and of `remove`, with the contract
  `req thread_token(?t); ens false;` and `assume_correct`. These are still trusted. The body of each is one `panic!`
  with formatted arguments, which this VeriFast cannot translate (it has no `std::fmt::rt::Argument`). `ens false`
  says that it does not return, which holds because a `panic!` never returns normally and the proof does not check
  unwinding (`-ignore_unwind_paths`, see Limits). Each is called only where its function panics (`index >= len`). A
  VeriFast change to translate such a `panic!`, so that these two can go, is in progress.
- `RawVecInner_own_mono`, `RawVec_own_mono` and `Vec_own_mono` are proved (VeriFast issue 610), with the lemma
  `points_to_at_lft_upcast` of this VeriFast's `bin/rust`.
- `std::intrinsics::ub_checks()` returns false in VeriFast's specifications, so the checks of
  `assert_unsafe_precondition!` are not verified (`-allow_dead_code`).

### Two trusted items of this VeriFast, new for this proof (approved 23 Dec 2026)

Both are in the VeriFast that `build-verifast.sh` builds (commit 201b7e59, on a6dc1607), and nowhere else. They are
what lets `RawVecInner_share_upcast` and `RawVec_share_upcast` be proved.

1. `bin/rust/std/lib.rsspec`, next to `Allocator_upcast`, verbatim:

```
    // TRUSTED (issue 610, shared form). Allocator_upcast for a shared allocator, as share_subtype is own_mono for <T>.share:
    // when A0 <: A1, &'k A0 <: &'k A1, and subtyping does nothing at run time, so the shared A0 allocator at l is a shared A1
    // allocator at the same place, with the same alloc_id. One way only; it gives no is_subtype_of fact.
    lem Allocator_share_upcast<A0, A1>(l: *A0);
        req type_interp::<A0>() &*& type_interp::<A1>() &*& [_]Allocator_share::<A0>(?k, ?t, l, ?alloc_id) &*& is_subtype_of::<A0, A1>() == true;
        ens type_interp::<A0>() &*& type_interp::<A1>() &*& [_]Allocator_share::<A1>(k, t, l as *A1, alloc_id);
```

2. The generated lemma `S_subtype`, in `src/rust_frontend/vf_mir_translator/vf_mir_translator.ml`
   (`gen_own_variance_proof_oblig`, after `S_upcast`), verbatim:

```
      (* TRUSTED, like S_upcast. The Reference (Subtyping and Variance): S<..0> is a subtype of S<..1> when each parameter is
         related as its variance (computed by rustc, the same variances as the obligations here) says: covariant ones X0 <: X1
         (lifetimes: 'x0 outlives 'x1), contravariant ones X1 <: X0, invariant ones equal (they are not split). Not generated
         when a parameter is bivariant. Needed where an obligation of an enclosing struct calls this struct's S_share_upcast,
         which asks for `is_subtype_of::<S<..0>, S<..1>>()` (RawVec's field `inner: RawVecInner<A>`). *)
      @ (if List.exists (fun v -> v = VarianceRd.Bivariant) variances then []
         else
           [
             Func
               ( adt_def_loc,
                 Lemma (false, None),
                 vf_tparams,
                 None,
                 name ^ "_subtype",
                 [],
                 false,
                 (None, None),
                 Some
                   ( List.fold_left (fun a1 a2 -> Sep (adt_def_loc, a1, a2)) (EmpAsn adt_def_loc) (lft_param_pres @ tparam_pres),
                     ("result", ExprAsn (adt_def_loc, CallExpr (adt_def_loc, "is_subtype_of", [ tp0; tp1 ], [], [], Static))) ),
                 false,
                 Some
                   ( [ ExprStmt (CallExpr (adt_def_loc, "#assume", [], [], [ LitPat (False adt_def_loc) ], Static)) ],
                     adt_def_loc ),
                 false,
                 [] );
           ]),
```

   For each local struct `S` with a user-written `.own` or `.share` and a parameter that is not invariant, VeriFast
   generates the trusted lemma
   `lem S_subtype<..0, ..1>(); req <the parameter facts of S_own_mono>; ens is_subtype_of::<S<..0>, S<..1>>() == true;`
   with the body `assume(false)`. This proof calls `RawVecInner_subtype<A0, A1>()` (which requires
   `is_subtype_of::<A0, A1>()`) and `RawVec_subtype`.

   **The condition under which `S_subtype` is sound:** it is generated under exactly the same condition as the
   obligations `S_own_mono` (and `S_share_upcast`, when `S` has a user-written `.share`), which VeriFast makes the proof
   prove; it is sound only together with them. It also relies on the trusted users of `is_subtype_of` that
   `bin/rust` already has (`own_mono`, `share_subtype`, `subtype_layout`, `points_to_upcast`/`points_to_downcast`,
   `points_to_at_lft_upcast`, `Allocator_upcast`), which take it to mean that the two types differ only in lifetimes.
   It is not generated when a parameter is bivariant, nor for enums or for types outside the crate.

## Limits

- Debug assertions on only: RawVec's proof takes `elem_layout.size() % elem_layout.align() == 0`, in the
  postcondition of `layout_array`, from a `debug_assert!`, so with debug assertions off it is refused. Moving the fact
  to the preconditions (`layout_array`, `try_allocate_in`, `RawVecInner::with_capacity_in`, whose callers pass
  `T::LAYOUT`, for which `size_align::<T>()` proves it) does not work: these are safe functions, so VeriFast checks
  them for every `Layout`, and a `Layout` need not have a size that is a multiple of its alignment. For such a layout
  the code allocates `size * capacity` bytes (`repeat_packed`), while RawVec's predicates describe a block of the
  layout `repeat(capacity)`, which is padded, may differ, and may not exist. Removing the gap means changing RawVec's
  predicates (its type invariant) to describe the packed layout.
- Panic paths are not checked: the proof runs with `-ignore_unwind_paths`, as for RawVec. So what happens when a
  destructor panics is not verified. For example, a `truncate` that set `len` after `drop_in_place` instead of before
  (so that a panicking destructor leaves the dropped elements in the vector, to be dropped again) would be accepted by
  VeriFast; only the refinement checker, which compares the code with the library's, refuses it.
- `insert` is not done: it calls the safe `insert_mut`, which returns `&mut T`, so its proof has to lend the new
  element out of the vector's borrow for `'a`, and it needs contracts for `RawVec::grow_one` and
  `RawVecInner::grow_one`.
- When `size_of::<T>() == 0` every element has the same address, so two runs of elements can be joined in either
  order; the proofs of `swap_remove` and `try_remove` name the runs (`array_at_lft_join2`, `array_at_lft_put`) so that
  VeriFast takes the right one.

## Running it

    PATH=<VeriFast>/bin:$PATH bash verify.sh
    PATH=<VeriFast>/bin:$PATH bash ../mod.rs-negative/verify.sh

VeriFast: github.com/tonygair/verifast, branch `vec-share-2026-12-23`, commit
201b7e59b3b7ee337339d28f304d94ce799e14f1 (Git tree 3b2ded08a621f7757dcd6db1d215d41bb91a5f4c), which is
`ownmono-2026-12-23` (a6dc1607) with the two trusted items above and their tests. `bash build-verifast.sh DIR` builds
it and checks the commit and the tree.
