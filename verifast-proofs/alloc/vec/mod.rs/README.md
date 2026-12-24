# Proof of functions of `Vec` (Challenge 23), with VeriFast

A partial solution of Challenge 23: 7 of its 36 functions (`set_len`, `from_nonnull_in` = `from_parts_in`,
`truncate`, `swap_remove`, `remove`, `push` and `insert`), plus `from_raw_parts_in` (not in the list; the raw-pointer
twin of `from_parts_in`) and the functions they call: `as_mut_ptr`, `as_ptr`, `len`, `try_remove`, `push_mut`,
`insert_mut`, `RawVec::grow_one` and `RawVecInner::grow_one`. Debug assertions on (see Limits). CI:
`.github/workflows/verifast-challenge-23.yml` builds the VeriFast below with `build-verifast.sh` and runs `verify.sh`
(VeriFast: 0 errors, 2801 statements, a number that `verify.sh` checks; then the refinement checker) and
`../mod.rs-negative/verify.sh` (48 mutants, each refused in the function or lemma it changes).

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
| `Vec::push` | Safe: exactly the contract its type gives (the vector owned and the value owned in; the vector owned out). Safety only: it says nothing about the elements |
| `Vec::push_mut` (which `push` calls) | Safe: exactly the contract its type gives (a full borrow of the vector for `'a` and the value in; a full borrow of the new element for `'a` out), plus `A: 'a`, which `&'a mut Vec<T, A>` implies (see the VeriFast changes below) |
| `Vec::insert` | Safe: as `push`, the contract its type gives, safety only. It panics if `index > len` |
| `Vec::insert_mut` (which `insert` calls) | Safe: as `push_mut`. The elements from `index` move up by one (`ptr::copy`), the new element is written at `index`; a zero-sized `T` is handled apart. It panics if `index > len` |
| `RawVec::grow_one` | Safe (`safety_proof` against RawVec's `.own`). Functionally: the capacity grows (`capacity0 < capacity1`) and the old elements are kept (`take(capacity0, vs1) == vs0`), or it panics |
| `RawVecInner::grow_one` | Unsafe: the same on bytes (`take(capacity0 * size, bs1) == bs0`), for an element layout whose size is a multiple of its alignment |

`RawVecInner::grow_amortized` and `finish_grow` (from VeriFast's RawVec proof) have contracts that now keep the old
bytes on success; `grow_amortized`'s precondition is `size == 0 || capacity0 < len + additional`. Its other caller
with a contract, `RawVecInner::try_reserve`, still verifies; `do_reserve_and_handle` (inside `RawVecInner::reserve`)
has no contract and is not verified.

The predicate `Vec` itself says nothing about the elements; the contracts of the unsafe functions carry them as
separate chunks. The ownership predicate `<Vec<T, A>>.own` (the buffer, the first `len` elements owned, the rest
uninitialized), used by the safe functions, is defined from them, with `Vec_own_mono` and `Vec_send` proved. The bound
`length <= capacity` is stated, and is also implied by the chunk of the uninitialized rest, whose size
`capacity - length` is a `usize`: deleting only the bound still verifies, deleting the bound and that chunk is refused
(mutant `*-req-no-len-bound`).

The sharing predicate `<Vec<T, A>>.share` (for `&Vec`) holds RawVec's sharing predicate, `0 <= len <= capacity`, and a
fractured borrow of the field `len` and the padding; it says nothing about the elements. Every obligation VeriFast
generates for it is proved: `Vec_share_mono`, `Vec_share_full`, `init_ref_Vec`, `Vec_sync` and `Vec_share_upcast`.
`RawVecInner_share_upcast` and `RawVec_share_upcast`, which `Vec_share_upcast` needs, are proved too, with the trusted
items A, B and D below. No `assume` is left in `verified/raw_vec/mod.rs`.

`push_mut` and `insert_mut` lend the new element out of the vector's borrow: they open the borrow of the vector
(`open_full_borrow_strong_`), do the work, close it again with the rest of the vector, and turn the element's part into
the plain `full_borrow` that the type asks for (`full_borrow_at_lft_to_full_borrow`, from VeriFast's `bin/rust`).
`push` and `insert` borrow the vector for a lifetime inside the function's own, so that `A` outlives it.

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
checks), with these changes: `current_memory` returns `self.ptr` as the library does; `into_box` has no contract (the
library's body), because its contract needs a model of `Box` that is not proved; `RawVecInner_share_upcast` and
`RawVec_share_upcast` are proved; and `grow_one` (both), `grow_amortized` and `finish_grow` have the contracts above.

## What is taken on trust

Every item the proof does not prove is listed here; nothing else in `verified/` is assumed.

- VeriFast's specifications in `bin/rust` (as for every VeriFast proof here), and the lemmas this VeriFast generates.
  Below are the trusted items A to C of this VeriFast that are new for this proof, and the trusted items D of earlier
  commits of the same fork (not in upstream VeriFast) that this proof calls.
- **5 functions with `assume_correct`** (their contracts are taken, their bodies are not verified):
  1. `handle_alloc_error` (`verified/alloc.rs`) and 2. `TryReserveError::kind` (`verified/collections/mod.rs`): the
     contracts of the same functions of the toolchain's `alloc` in VeriFast's `bin/rust/std/lib.rsspec`, copied.
     RawVec's `handle_error` calls them. Each also has `safety_proof { assume(false); }`: the check of its contract
     against the one its type gives is assumed, not proved.
  3. to 5. the nested functions `assert_failed` of `swap_remove`, of `remove` and of `insert_mut` (`verified/vec/mod.rs`),
     with the contract `req thread_token(?t); ens false;`. The body of each is one `panic!` with formatted arguments,
     which this VeriFast cannot translate (it has no `std::fmt::rt::Argument`). `ens false` says that it does not
     return, which holds because a `panic!` never returns normally and the proof does not check unwinding
     (`-ignore_unwind_paths`, see Limits). Each is called only where its function panics.
- `std::intrinsics::ub_checks()` returns false in VeriFast's specifications, so the checks of
  `assert_unsafe_precondition!` are not verified (`-allow_dead_code`).
- `RawVecInner_own_mono`, `RawVec_own_mono` and `Vec_own_mono` are proved (VeriFast issue 610), with the trusted
  lemmas `points_to_at_lft_upcast`, `upcast_refl` and `subtype_layout` (items D).

### Three trusted items of this VeriFast, new for this proof

They are in the VeriFast that `build-verifast.sh` builds (commit 00f7be95), and nowhere else. Items A and B (approved
23 Dec 2026) let `RawVecInner_share_upcast` and `RawVec_share_upcast` be proved; item C (approved 24 Dec 2026) lets
`grow_one` keep the old elements.

A. `bin/rust/std/lib.rsspec`, next to `Allocator_upcast`, verbatim:

```
    // TRUSTED (issue 610, shared form). Allocator_upcast for a shared allocator, as share_subtype is own_mono for <T>.share:
    // when A0 <: A1, &'k A0 <: &'k A1, and subtyping does nothing at run time, so the shared A0 allocator at l is a shared A1
    // allocator at the same place, with the same alloc_id. One way only; it gives no is_subtype_of fact.
    lem Allocator_share_upcast<A0, A1>(l: *A0);
        req type_interp::<A0>() &*& type_interp::<A1>() &*& [_]Allocator_share::<A0>(?k, ?t, l, ?alloc_id) &*& is_subtype_of::<A0, A1>() == true;
        ens type_interp::<A0>() &*& type_interp::<A1>() &*& [_]Allocator_share::<A1>(k, t, l as *A1, alloc_id);
```

B. The generated lemma `S_subtype`, in `src/rust_frontend/vf_mir_translator/vf_mir_translator.ml`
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

C. `bin/rust/std/lib.rsspec`, `Allocator::grow`: on success the new block starts with the old block's bytes. The
   new trusted text is only the Ok arm's `?bs1` and `take(old_layout.size(), bs1) == bs` (before, the new block's
   bytes were `_`). Verbatim:

```
        // TRUSTED (Ch23 insert): on success the new block starts with the old block's bytes. grow's docs (core alloc/mod.rs)
        // say only that "All bytes past `old_layout.size()` should be assumed to be uninitialised", so the bytes before it
        // are kept; grow_zeroed "Behaves like `grow`" and states it: "Bytes `0..old_layout.size()` are preserved". The
        // default body copies old_layout.size() bytes (copy_nonoverlapping), as does Global's; std's RawVec relies on it.
        unsafe fn grow<'a>(self: &'a Self, ptr: std::ptr::NonNull<u8>, old_layout: Layout, new_layout: Layout) -> std::result::Result<std::ptr::NonNull<[u8]>, AllocError>;
        /*@
        req thread_token(?t) &*&
            Allocator::<&'a Self>(t, self, ?alloc_id) &*&
            alloc_block_in(alloc_id, ptr.as_ptr(), old_layout) &*&
            array_at_lft_(alloc_id.lft, ptr.as_ptr(), old_layout.size(), ?bs) &*&
            old_layout.size() <= new_layout.size();
        @*/
        /*@
        ens thread_token(t) &*& Allocator::<&'a Self>(t, self, alloc_id) &*&
            match result {
                Result::Ok(new_ptr) =>
                    alloc_block_in(alloc_id, new_ptr.as_ptr() as *u8, new_layout) &*&
                    array_at_lft_(alloc_id.lft, new_ptr.as_ptr() as *u8, new_layout.size(), ?bs1) &*& take(old_layout.size(), bs1) == bs &*&
                    new_layout.size() <= new_ptr.len() &*&
                    is_valid_layout(new_ptr.len(), new_layout.align()) == true,
                Result::Err(e) =>
                    alloc_block_in(alloc_id, ptr.as_ptr(), old_layout) &*&
                    array_at_lft_(alloc_id.lft, ptr.as_ptr(), old_layout.size(), bs)
            };
        @*/
        //@ on_unwind_ens thread_token(t) &*& Allocator::<&'a Self>(t, self, alloc_id);
```

   **Caveat:** this is an inference from the documentation, not a sentence of it. `grow`'s own docs say only that the
   bytes past `old_layout.size()` are to be taken as uninitialised; the sentence "Bytes `0..old_layout.size()` are
   preserved from the original allocation" is in the docs of `grow_zeroed`, which "Behaves like `grow`". The default
   body of `grow` and `Global`'s both copy (or `realloc`) the old bytes. No `Allocator` implementation is checked
   against this specification here: an `unsafe impl Allocator` whose `grow` kept fewer bytes would break this proof's
   assumption (and, arguably, the spirit of the docs).

### D. Trusted items of earlier commits of this VeriFast fork that this proof calls

These are in `ownmono-2026-12-23` (a6dc1607) already, which the earlier version of this proof was pinned to, and are
not in upstream VeriFast. They are listed because this proof now calls them.

- The generated lemmas `S_fields_upcast`, `S_padding_upcast` and `S_padding_downcast` (fork commit abbea7c3, in
  `vf_mir_translator.ml`), with the body `assume(false)`, generated with the obligation `S_share_upcast` of a local
  struct `S` with a user-written `.share`. Their comment there, verbatim:

```
      (* TRUSTED, like S_upcast above. Subtyping does not exist at run time, so each field of an S<..0> is the same place as that
         field of the S<..1> at the same address, and so is the padding. For a `.share` that treats the fields separately. *)
```

  `S_fields_upcast(l)` requires `is_subtype_of::<S<..0>, S<..1>>()` and gives, for each field `f` that is not zero-sized, that `&(*l).f` and
  `&(*(l as *S<..1>)).f` are the same pointer; `S_padding_upcast` and `S_padding_downcast` move a fraction of `S`'s
  padding chunk between the two types at the same address. This proof calls them for `RawVecInner`, `RawVec` and `Vec`
  in the three `*_share_upcast` proofs.
- In `bin/rust/rust_belt/general.rsspec`, verbatim:

```
// TRUSTED (issue 610). The four lemmas above for any type: an upcast to the same type leaves the value unchanged. For the
// fields of `S_own_mono` whose type has no parameter of S, such as a `Unique<u8>` or a parameter-free struct. It applies
// only when both type arguments are the same type: `upcast::<S<'a0>, S<'a1>>` is a different term, and nothing here
// says that one type is a subtype of another.
lem upcast_refl<T>(x: T);
    req true;
    ens upcast::<T, T>(x) == x;
```

```
// TRUSTED (Ch18 S6). Subtyping only concerns lifetimes, which do not exist at run time, so the layouts are equal.
lem subtype_layout<T0, T1>();
    req is_subtype_of::<T0, T1>() == true;
    ens std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &*& std::mem::align_of::<T0>() == std::mem::align_of::<T1>();
```

- In `bin/rust/rust_belt/points_to_at_lifetime.rsspec`, verbatim:

```
// TRUSTED (issue 610). As points_to_upcast in general.rsspec, for a place held until lifetime k: subtyping only concerns
// lifetimes, so the place that holds v at T0 holds upcast(v) at a supertype T1 (Box<T0> and Vec<T0> coerce to Box<T1> and
// Vec<T1>). One way only: there is no downcast, so a T1 value is never read back as a T0. For `S_own_mono` of a struct
// that owns initialised memory, such as Vec.
lem points_to_at_lft_upcast<T0, T1>(p: *T0);
    req is_subtype_of::<T0, T1>() == true &*& [?f]points_to_at_lft::<T0>(?k, p, ?v);
    ens [f]points_to_at_lft::<T1>(k, p as *T1, upcast::<T0, T1>(v));
```

### Other changes in this VeriFast (not trusted text)

- Implied bounds on type parameters (commits 313a9113, 3d35458a): for every type parameter `P` under a reference
  `&'r` in a function's parameters (through ADT arguments, tuples and slices), the generated contract gets the
  precondition `lifetime_inclusion('r, lft_of_type::<P>()) == true`, that is `P: 'r`, which Rust's well-formedness
  check guarantees, as for the bounds between lifetimes that VeriFast already generated. Verified callers prove it at
  each call. Not for trait impl fns and trait default fns, whose contracts must follow from the trait fn's, and not for
  parameters marked `#[may_dangle]` (and the fns a `#[may_dangle]` drop can reach). `push_mut` and `insert_mut` need
  `A: 'a`.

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
- `push`, `push_mut`, `insert` and `insert_mut` are proved safe (their types' contracts), not functionally: the
  borrow that `push_mut` and `insert_mut` return hides the element list, so no contract says which elements the
  vector holds after. `grow_one`'s contracts are functional.
- `RawVec::grow_one` is proved for any length; its callers (`push_mut`, `insert_mut`, and `VecDeque::grow`) call it
  when `len == capacity`, but its contract does not ask for that.
- When `size_of::<T>() == 0` every element has the same address, so two runs of elements can be joined in either
  order; the proofs of `swap_remove`, `try_remove` and `insert_mut` name the runs (`array_at_lft_join2`,
  `array_at_lft_put`, `array_at_lft__prefix`, `array_at_lft_split_bytes`) so that VeriFast takes the right one.
- Not done: the other 29 functions of the challenge, among them `push_within_capacity`, `pop`, `append`, `clear`,
  `drain`, `retain_mut`, `dedup_by`, `split_off`, `leak` and `from_raw_parts`. `reserve` is not done either; the
  grow chain it needs is there, but `do_reserve_and_handle` has no contract yet.

## Running it

    PATH=<VeriFast>/bin:$PATH bash verify.sh
    PATH=<VeriFast>/bin:$PATH bash ../mod.rs-negative/verify.sh

VeriFast: github.com/tonygair/verifast, branch `ch23-insert-vf-2026-12-23`, commit
00f7be95d1424ab250905bdcd5ee1d0366a31951 (Git tree 15edd5a4f1a5da56b713921eeaa32e7ef4e17a57). It is
`vec-share-2026-12-23` (201b7e59, which is `ownmono-2026-12-23`, a6dc1607, with trusted items A and B and their
tests) with the implied type-parameter bounds and trusted item C, and their tests. `bash build-verifast.sh DIR` builds
it and checks the commit and the tree.
