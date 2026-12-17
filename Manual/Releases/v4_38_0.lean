/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Joscha Mennicken
-/

import VersoManual
import Manual.Meta
import Manual.Meta.Markdown

open Manual
open Verso.Genre
open Verso.Genre.Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "Lean 4.38.0-rc1 (2026-12-17)" =>
%%%
tag := "release-v4.38.0"
file := "v4.38.0"
%%%

:::warn
These release notes describe a _release candidate_, not the final release.
They may be incomplete and are subject to change.
:::

For this release, 251 changes landed.
In addition to the 62 feature additions
and 97 fixes listed below,
there were 5 refactoring changes,
2 documentation improvements,
49 performance improvements,
2 improvements to the test suite,
and 34 other changes.

# Language

```markdown

- [#16919](https://github.com/leanprover/lean4/pull/16919)
  adds raw terms `raw⟦ … ⟧`: a fully explicit input format for terms that is parsed directly into an `Expr`. It avoids `Syntax` trees, namespace resolution, macro expansion, unification, typeclass resolution, coercions or numeral elaboration, and is in particular suited for large data and tool-generated terms and proofs. Holes can explicitly invoke type class resolution or other tactics. The term/tactic `show_raw_term e` shows the raw representation of the elaboration of `e`; use this (for now) to explore the syntax. In `sym` mode the idiom `sym => refine raw⟦ … ⟧` is a fast path that efficiently handles many holes under the same binder.

- [#17214](https://github.com/leanprover/lean4/pull/17214)
  makes the `do` elaborator report "mutable variable `x` cannot be shadowed" for every binder that names a `mut` variable. Before, the elaborator accepted `let rec x`, the binders of a `fun x => do← …` argument, `if h :` (and so `while h :`), `match h :`, `for h :` and the `(eq := h)` binder of `let` and `have`, and wrote the binder's value back into the `mut` variable.

- [#17206](https://github.com/leanprover/lean4/pull/17206)
  makes `mut` reassignments, `return`, `break` and `continue` inside a nested action `(← …)` take effect when the enclosing `do` element is inside an `if`, `match`, `for` or `try`. The `finally` check now also rejects a reassignment made through a nested action.

- [#17193](https://github.com/leanprover/lean4/pull/17193)
  fixes the deprecation machinery so that you are warned about ill-formed deprecations even if the deprecation linter itself is disabled.

- [#17176](https://github.com/leanprover/lean4/pull/17176)
  makes `PUnit` live in `Type u` rather than `Sort u`, and introduces `SUnit : Sort u`, meant to replace it where necessary for metaprograms.

- [#17168](https://github.com/leanprover/lean4/pull/17168)
  fixes a regression where `nofun`, `nomatch` and `match` with omitted cases failed with `unknown goal` and panicked with `loose bvar in expression` on inductive families whose constructor indices are numerals at a parameter-dependent type, such as `(0 : Fin (n + 1))`.

- [#17106](https://github.com/leanprover/lean4/pull/17106)
  changes the sort of `PProd` and `PSigma` from `Sort (max 1 u v)` to `Sort (max u v)`. This change is made possible by the changes to large elimination done in #16595.
  This PR furthermore removes the `bootstrap.inductiveCheckResultingUniverse` option, made useless by #17108.

- [#17161](https://github.com/leanprover/lean4/pull/17161)
  disables the core missing docs linter (which is different from the Batteries missing docs linter!) for declarations which are deprecated.

- [#16524](https://github.com/leanprover/lean4/pull/16524)
  fixes a rare case where the kernel would lose the binder information of a nested occurrence when type-checking nested types. Fixing this also revealed a separate issue, wherein nested types with syntactically different but definitionally equal nested occurrences constructed ill-formed `sizeOf_<n>_eq` lemmas, leading to an error. This PR also solves this issue.

- [#17142](https://github.com/leanprover/lean4/pull/17142)
  fixes an issue where `structure`/`class` was not validating that none of the parents had metavariables, leading to errors being reported by the kernel rather than during elaboration. In particular, non-subobject parent structures were not being checked. Closes #16714.

- [#16970](https://github.com/leanprover/lean4/pull/16970)
  adds special handling for one-field-structure constructors and projections to the `cases` tactic. Both previously required bare variables in certain positions in order to succeed. Elimination of `.mk v =?= f x` failed. After this change, this works, and `cases` permits variables that are wrapped in said constructors and projections, or towers thereof. Projections and constructors of *classes* with only one field are not inverted. See also #16948. In rare situations, the behavior of `cases` changes. Exactly one proof in Mathlib required an adjustment.

- [#17137](https://github.com/leanprover/lean4/pull/17137)
  makes `collectAxioms` throw an error by default when the constant depends on imported declarations whose bodies are not loaded under the module system, instead of running `lake collect-axioms` in a separate process. The new parameter `onUnresolved` selects `.interactive` to collect their axioms via Lake for display, or `.ignore` to leave them out. `#print axioms` is unchanged.

- [#17138](https://github.com/leanprover/lean4/pull/17138)
  modifies the elabAsElim elaboration procedure to eta reduce the inferred motive if possible. Closes #16703

- [#17012](https://github.com/leanprover/lean4/pull/17012)
  enables declarations that become deprecated through an attribute that applies other attributes, such as `@[to_additive (attr := deprecated)]`, no longer warn about the deprecated constants they use, just like declarations marked `@[deprecated]` directly.

- [#17132](https://github.com/leanprover/lean4/pull/17132)
  fixes a kernel error in `Sym.simp` when it rewrites under a lambda whose function type lives in a universe that may be `0`, such as `α → α` with `α : Sort u`.

- [#17125](https://github.com/leanprover/lean4/pull/17125)
  fixes termination checking of an exposed definition containing a `let rec` that captures local variables and has a `by` proof mentioning the recursive call, which previously failed with "insufficient number of parameters at recursive application". Reported in https://github.com/leanprover/lean4/pull/10723#issuecomment-6219721347.

- [#17124](https://github.com/leanprover/lean4/pull/17124)
  fixes the generation of functional induction principles for functions defined by well-founded recursion whose termination proof uses a tactic that abstracts its proof into an auxiliary theorem, such as `grind`. Previously this could fail with `Internal error in foldAndCollect: Cannot reduce application`. Fixes #10838.

- [#10565](https://github.com/leanprover/lean4/pull/10565)
  lets the kernel instantiate a recursor's rule directly, instead
  of first creating a beta-redex `(fun args fields => …) args fields`,
  looking that up in the cache, reducing it, and adding a new cache entry.

- [#17122](https://github.com/leanprover/lean4/pull/17122)
  makes `leanchecker --from-export` accept declarations that reduce byte array literals without mentioning `UInt8.ofNat`, such as `theorem t : decide (b"ab" = b"ab") = true := rfl`, which it previously rejected with "unknown constant 'UInt8.ofNat'".

- [#16917](https://github.com/leanprover/lean4/pull/16917)
  adds byte array literals to `Lean.Expr`, written `b"..."`, which the kernel can inspect natively: `ByteArray.size` and `ByteArray.getAsNat!` evaluate in constant time on literals. Equality of byte arrays reduces in the kernel in linear time, `simp`, `cases` and `grind` decide equalities of byte array literals, and byte array literals can be used in patterns. Closes #16898, fixes #17095.

- [#17086](https://github.com/leanprover/lean4/pull/17086)
  fixes kernel type checking of a `partial_fixpoint` definition and its monotonicity proof taking time exponential in the nesting depth of overlapping matches when the body contains a `have` or a beta-redex.

- [#17087](https://github.com/leanprover/lean4/pull/17087)
  fixes kernel type checking of the fixpoint equation of a mutual `partial_fixpoint` block taking time exponential in the nesting depth of overlapping matches.

- [#17027](https://github.com/leanprover/lean4/pull/17027)
  replaces the old deriving handler for `ToExpr` with a new one based on the new `Lean.Meta.Deriving` framework (#15320).

- [#17019](https://github.com/leanprover/lean4/pull/17019)
  replaces the old deriving handler for `Hashable` with a new one based on the new `Lean.Meta.Deriving` framework (#15320). It also implements faster hashing for structures (#11818).

- [#17064](https://github.com/leanprover/lean4/pull/17064)
  makes equation lemma generation faster for definitions by `match` on literals, and raises the number of `String` alternatives it can handle. A definition with 168 `String` alternatives now gets its equation lemmas; before, generation failed with "maximum recursion depth has been reached". On `big_match_string.lean` (128 alternatives) the number of instructions drops by 13%.

- [#17021](https://github.com/leanprover/lean4/pull/17021)
  fixes exponential elaboration time when types contain deeply shared subterms (as produced by chains of `letI`/`haveI`). Unification via `getFunInfo` and the `linter.unusedSectionVars` linter now take time linear in the size of the term as a DAG.

- [#15320](https://github.com/leanprover/lean4/pull/15320)
  adds a new framework for deriving handlers that uses `MetaM` operations directly instead of going through syntax.

- [#16933](https://github.com/leanprover/lean4/pull/16933)
  deprecates the `refine'`, `have'`, `let'` and `refine_lift'` tactics.

- [#16948](https://github.com/leanprover/lean4/pull/16948)
  adds special handling for one-field-structure constructors and projections to the `induction` tactic. Both previously required bare variables in certain positions in order to succeed. After this change, they also permit variables that are wrapped in said constructors and projections, or towers thereof. *Classes* with only one field are not inverted.

- [#15556](https://github.com/leanprover/lean4/pull/15556)
  removes the axiom data recorded in `.olean` files for `#print axioms`, so a module's `.olean` no longer changes when a proof starts or stops using an axiom and downstream modules are not rebuilt. In a `module`, where the proofs of imported declarations are not loaded, `#print axioms` and `collectAxioms` now run `lake collect-axioms`, which loads the private data of the imported modules and collects the axioms there. `#eval` keeps refusing expressions that depend on `sorry` in declarations of the current module or in the compiled code of imported declarations, but no longer detects `sorry` in the proofs of imported declarations.

- [#16595](https://github.com/leanprover/lean4/pull/16595)
  adds various flags to inductive declarations, as defined in #14977.
  The PR also changes the following:
  - The new flags are added to the export format
  - Some rarely used projections which used to be accepted in past (eg those of `Exists.{0}` and `NonEmpty.{0}`) are elaborated away into recursor calls to avoid downstream errors (i.e. merges #16676)
  - Inductive types which don't have large elimination don't generate recursor rules anymore
  - The new flags are used in relevant places, in both the elaborator and the kernel
  - `Quot.{u}` now lives in `Sort (max 1 u)` rather than `Sort u` (i.e. merges #15023)

- [#15198](https://github.com/leanprover/lean4/pull/15198)
  ports Lean4Lean's level equality algorithm to Lean core, and uses it for both the kernel and the elaborator. For performance reasons, the new algorithm is only used as a fallback in cases where the old algorithm would fail.

- [#16941](https://github.com/leanprover/lean4/pull/16941)
  fixes the derivation of `fixpoint_induct` for `partial_fixpoint` definitions whose result type is a `PProd`, which previously failed with "Cannot derive fixpoint induction principle".

- [#16772](https://github.com/leanprover/lean4/pull/16772)
  adds the option `meta.restrict`. Modules elaborated with `-Dmeta.restrict=true` are prevented, on a best-effort basis, from running arbitrary metaprograms during elaboration.

- [#16693](https://github.com/leanprover/lean4/pull/16693)
  makes `native_decide` fail unless the user has explicitly opted in to trusting the Lean compiler.

- [#16921](https://github.com/leanprover/lean4/pull/16921)
  makes the `constructorNameAsVariable` linter compute the weak head normal form of binder types with `whnfR` instead of `whnf`, so that it no longer fails with an error (e.g. maximum recursion depth) on binders whose types are expensive to unfold. The linter now only sees through reducible definitions to find the inductive type.

- [#16444](https://github.com/leanprover/lean4/pull/16444)
  makes `if let pat := d then t else e` parse only as `if let` when a line of `d` starts left of the `let` keyword. Before, the parser also accepted the text as `if (let pat := d; c) then t else e` and produced a choice node.

- [#16896](https://github.com/leanprover/lean4/pull/16896)
  expands the unit-like criteria to handle pi-types whose codomain are unit-like, and structures whose fields are all unit-like or proof-irrelevant.

- [#16881](https://github.com/leanprover/lean4/pull/16881)
  strengthens the induction principles that `partial_fixpoint` generates (`fixpoint_induct`, `mutual_fixpoint_induct`, `partial_correctness`, `mutual_partial_correctness`): the induction step may now also assume that the approximation lies below the defined function. In `partial_correctness` this hypothesis is stated as `∀ x r, f' x = some r → f x = some r`. A step can thus use facts already proved about the function at its recursive calls, instead of carrying them in the motive. The approximations are now named with a prime (`f'`), so that the hypothesis shows the function itself as `f` rather than `_root_.f`.

- [#16882](https://github.com/leanprover/lean4/pull/16882)
  states the hypothesis of `Lean.Order.admissible_flatOrder` as `P b` instead of `P (FlatOrder.mk b b)`, so that downstream modules that define their own flat CCPO for `partial_fixpoint` (e.g. for an `Except`-like monad with a fixed error as bottom) can discharge it without `import all Init.Internal.Order.Basic`.

- [#16830](https://github.com/leanprover/lean4/pull/16830)
  fixes several problems with the function `keysAsPattern` which is used for formatting for the `#discr_tree_key` command:
  * Projection applications are formatted correctly now: In the array of keys the structure comes after the arguments, so it has to be formatted last
  * Strings are quoted now
  * There are no longer two spaces between `∀` and its argument

- [#16483](https://github.com/leanprover/lean4/pull/16483)
  fixes #15776, a bug introduced by #14624. When a metavariable is pruned, i.e., replaced with a metavariable with a smaller context or parameter list, the new metavariable is now also marked instance-typed if the old metavariable was.

- [#16742](https://github.com/leanprover/lean4/pull/16742)
  fixes a non-critical bug in `add_inductive` whereby constructors of the type being defined could occur in parameters of nested occurrences of said type. The context in which such a thing was accepted is so restricted this could not lead to any soundness issue.

- [#15374](https://github.com/leanprover/lean4/pull/15374)
  eta-expands partial recursor applications when the major is missing and is an eta-expandable structure or of a K-like type.

- [#16707](https://github.com/leanprover/lean4/pull/16707)
  fixes a performance issue where smart unfolding could take exponential time on function arguments with shared subterms. The new regression tests expose the slowdown. The `loop` and `acc` proofs now take about 21 and 42 heartbeats, respectively.

- [#14896](https://github.com/leanprover/lean4/pull/14896)
  completes #12973: theorems are now opaque to the kernel as well, which until now would still delta-reduce them. The value of a theorem no longer affects whether a declaration type-checks, so conflicting theorem declarations of the same type can no longer make type checking depend on import order.

- [#16590](https://github.com/leanprover/lean4/pull/16590)
  fixes the functional induction principle for structurally recursive functions with a `match` on the decreasing argument whose discriminants cannot all be abstracted in the goal, because some other variable mentions a discriminant and is not generalized, as with `have`-bound proofs in `String.Slice.Pos.prevAux.go` or dependent parameters in `Vector.mapFinIdxM.map`. Previously deriving the principle failed with "failed to transform matcher".

- [#16684](https://github.com/leanprover/lean4/pull/16684)
  fixes two cases where `rfl` could produce a proof that the kernel rejects. Both arise when a structurally recursive definition applies the result of a `match` to an extra argument.

- [#16683](https://github.com/leanprover/lean4/pull/16683)
  fixes smart unfolding of structurally recursive definitions that return function types. If unfolding requires a `match` in the domain or codomain to reduce, the application stays folded until that match can select a branch.

- [#16682](https://github.com/leanprover/lean4/pull/16682)
  fixes a smart unfolding bug that could make `rfl` close a goal during elaboration and produce a proof the kernel rejected.

- [#16588](https://github.com/leanprover/lean4/pull/16588)
  fixes the functional induction principle of structurally recursive functions that contain a partially applied recursive call, such as `have g := f n` for a function `f` of two arguments, as in `BitVec.instDecidableForallBitVec`. Previously the call was not folded back to a call of `f`, and the kernel rejected the principle with a `let-declaration type mismatch`. Now such a call yields an induction hypothesis quantified over the missing arguments, as it already did for well-founded recursion.

- [#16585](https://github.com/leanprover/lean4/pull/16585)
  fixes the functional induction principle when a recursive call inside a `match` on the decreasing argument ends up in a hypothesis, e.g. `if (match n with | n+1 => h n | _ => 0) = 0 then … else …`. Previously such a call was not folded back to a call of the function, leading to an internal error or a kernel error about free variables. It also makes deriving the principle linear rather than exponential in the nesting depth of such `match`es.

- [#16589](https://github.com/leanprover/lean4/pull/16589)
  fixes the "Cannot derive functional induction principle … still depends on" error that occurred when a recursive call inside a `match` alternative is under a binder that is not a case split, e.g. under `>>= fun ys => …` or `||`. This also affects `Std.Tactic.BVDecide.BVExpr.decEq` and `BVLogicalExpr.decEq`.

- [#16667](https://github.com/leanprover/lean4/pull/16667)
  simplifies the hypotheses of the equation lemmas generated for a `match` whose discriminant is not a variable. For example, for `match (10, 20), s with | (10, 30), _ => 1 | (10, 20), "x" => 2 | (30, _), _ => 3 | _, _ => 4`, the last equation was `∀ s, ((10, 20) = (10, 20) → s = "x" → False) → f s = 4`, and it is now `∀ s, (s = "x" → False) → f s = 4`. A hypothesis that holds trivially, such as `∀ fst, (1, "c") = (fst, "b") → s = "x" → False`, is no longer included.

- [#16666](https://github.com/leanprover/lean4/pull/16666)
  fixes the generation of equation lemmas for a `match` whose discriminant is not a variable and contains literals, such as `match (n, 'c'), s with | (_, 'b'), "x" => 1 | _, _ => 2`. It failed or timed out for most literal types, and produced vacuous equations such as `n + 1 = 0 → f s n = 1`. As part of the fix, `cases` now closes a goal with a hypothesis that equates two different literals (`Nat`, `Int`, `Char`, `Fin n`, `BitVec n`, `UInt8`…`UInt64`, `Int8`…`Int64`) or has the form `x + k = 0` with `k` a positive numeral, and literals of type `Int8`…`Int64` are compiled as `match` values, as for `UInt8`…`UInt64`.

- [#16655](https://github.com/leanprover/lean4/pull/16655)
  makes sure the type-checker doesn't know the inductive types getting declared are indeed inductive when type-checking constructors. This avoids issues in where, when checking these constructors, `infer_proj` and `is_eta_unit_like` would try to access the type's constructors before they're correctly declared, leading to unexpected behaviour.

- [#16661](https://github.com/leanprover/lean4/pull/16661)
  fixes the generation of equation lemmas for a definition by `match` where one discriminant is not a variable and another one is, such as `match n + 1, s with | k + 1, "c" => k | _, _ => 0`. It failed with `failed to generate equational theorem`.

- [#13851](https://github.com/leanprover/lean4/pull/13851)
  restricts `Acc.rec` and other recursors for recursive `Prop` inductives to motives in `Prop`, removing large elimination for them while preserving it for non-recursive subsingleton-style products like `Eq`, `And`, `Iff`, `Or`, and `Unit`. The motivation is to ensure the kernel never has to look at a proof term of a `Prop`, which would in turn enable downstream tooling (e.g. external checkers) to drop proof subterms after typechecking.

- [#16637](https://github.com/leanprover/lean4/pull/16637)
  extends `GuessLex` so that it is able to handle types with a custom `WellFoundedRelation` instance.

- [#16635](https://github.com/leanprover/lean4/pull/16635)
  fixes an issue where incorrect info would be associated with identifiers that share a name with others. This is because they were compared using ==, but BEq on Syntax ignores positions, so different `x`s in the same term were mistakenly equated.

- [#16626](https://github.com/leanprover/lean4/pull/16626)
  removes the experimental `idbg` term and `do` element together with its runtime support. The feature never left its experimental state and did not see any significant use.

- [#16606](https://github.com/leanprover/lean4/pull/16606)
  makes the elaboration time of `do` blocks with many postponed elements linear instead of cubic in the length of the block. For 80 elements `let pᵢ ← pure ⟨i, i⟩; let _qᵢ : Nat × Nat := pᵢ`, the instruction count drops from 5.80G to 1.04G.

- [#16603](https://github.com/leanprover/lean4/pull/16603)
  reduces the elaboration time of long `do` blocks with many `if` or `match` statements. For 800 statements `if b i then xⱼ := xⱼ + i` over 20 variables `let mut xⱼ : Nat := 0`, the instruction count drops from 14.65G to 11.71G.

- [#16582](https://github.com/leanprover/lean4/pull/16582)
  makes elaboration of `do` blocks with many `if` or `match` statements over untyped `let mut` variables quadratic instead of cubic in the length of the block. For 200 statements `if b i then xⱼ := xⱼ + i` over 20 variables `let mut xⱼ := 0`, the instruction count drops from 145G to 34.6G.

- [#16579](https://github.com/leanprover/lean4/pull/16579)
  removes quadratic behavior from the universe linter.

- [#16557](https://github.com/leanprover/lean4/pull/16557)
  makes the elaboration time of long `else if` chains in `do` blocks linear in the number of branches, and it reduces the elaboration time of deeply nested `if` and `for` elements.

- [#16555](https://github.com/leanprover/lean4/pull/16555)
  reduces the elaboration time of `do` blocks with many `if`, `match`, `let` or `for` elements that share a continuation. For example, a block of 800 statements `if b i then xⱼ := xⱼ + i` over 20 `let mut` variables takes half the instructions.

- [#16572](https://github.com/leanprover/lean4/pull/16572)
  fixes the functional induction principle for mutual structural recursion when a recursive call is not under a case split at the top of a function body (e.g. `Nat.succ (match a with | .wrap b => g b | _ => 0)`). The induction hypotheses collected for one function's case leaked into the cases of the other functions, giving spurious hypotheses and, if they mentioned the other function's parameters, a kernel error about free variables. The minor premises of the `.brecOn` application and the components of a `PProd.mk` are now built with `M2.branch`, like the other branching points in `buildInductionBody`.

- [#16571](https://github.com/leanprover/lean4/pull/16571)
  makes global name resolution faster in files with many `open` commands. The new benchmark `elab_bench/many_opens.lean` uses 44% fewer instructions.

- [#16543](https://github.com/leanprover/lean4/pull/16543)
  makes the `do` elaborator linear instead of quadratic in the nesting depth of binds whose continuation is a nested `do` block, such as long chains of `match (← …) with | some r => pure r | none => (do …)`.

- [#16548](https://github.com/leanprover/lean4/pull/16548)
  makes the kernel's `maxHeartbeats` limit apply to each declaration separately, and makes kernel checking never count toward the elaborator's `maxHeartbeats` limit of the enclosing command.

```

# Library

```markdown

- [#17246](https://github.com/leanprover/lean4/pull/17246)
  fixes the Emscripten build of the runtime and the Windows failure of `uv_exit_echo_peer_flush`.

- [#17190](https://github.com/leanprover/lean4/pull/17190)
  changes the definition of `Trans` to be sort-polymorphic. That means that `Trans r s t` is now a proposition if the result type of `t` lives in `Prop`, allowing us to define `IsTrans r` downstream as an `abbrev` for `Trans r r r`.

- [#17208](https://github.com/leanprover/lean4/pull/17208)
  fixes four cases where finishing the program after `main` returns lost a result or failed an operation that could still complete.

- [#16701](https://github.com/leanprover/lean4/pull/16701)
  makes the program finish its libuv operations before it ends. When `main` returns, pending TCP/UDP writes and TCP shutdowns get up to 2 seconds to complete and every other pending libuv operation fails with an error for which the new `IO.Error.isCanceled` holds, so that a task waiting on I/O no longer keeps the program from exiting and no libuv callback runs after the task manager is gone. `IO.Process.exit` gives pending writes and shutdowns up to its new `gracePeriodMs` argument (2 seconds by default). Once the program is finishing, every new libuv operation fails the same way.

- [#17203](https://github.com/leanprover/lean4/pull/17203)
  performs some minor maintenance on `Init.WF`.

- [#16640](https://github.com/leanprover/lean4/pull/16640)
  renames the monotonicity lemmas `WP.wp_monotone*` of `Std.WP` to `WP.wp_mono*`, the Std spelling of the `mono` keyword. The old names remain as deprecated aliases.

- [#17183](https://github.com/leanprover/lean4/pull/17183)
  changes `public section` to `@[expose] public section` in `Init/Data/SInt/Float.lean` and `Init/Data/SInt/Float32.lean`. The definitions there (`Float.toInt8`…`toInt64`, `Int8.toFloat`…`Int64.toFloat`, and the `Float32` counterparts) are defined through `Float.Model`, as in the other float files, but without `@[expose]` their bodies can't be unfolded from another module. So theorems about the signed conversions can't be proved downstream, while the unsigned ones in `Init/Data/Float.lean` can.

- [#17139](https://github.com/leanprover/lean4/pull/17139)
  cleans up `Prod.Lex`.

- [#17130](https://github.com/leanprover/lean4/pull/17130)
  renames `Nat.isPowerOfTwo` to `Nat.IsPowerOfTwo` to adhere to the naming convention.

- [#17131](https://github.com/leanprover/lean4/pull/17131)
  renames `Nat.hasNotBit` to `Lean.HasNotBit`.

- [#17112](https://github.com/leanprover/lean4/pull/17112)
  cleans up `Nat.isValidChar` and friends.

- [#17052](https://github.com/leanprover/lean4/pull/17052)
  adds `UInt64.mulHi`, the high 64 bits of the 128-bit product of two `UInt64`s, and `UInt64.divWide`, the quotient of the 128-bit number `hi * 2 ^ 64 + lo` by a `UInt64`, which is exact when `hi` is less than the divisor.

- [#17101](https://github.com/leanprover/lean4/pull/17101)
  renames `Option.SomeLtNone.(le|lt)` to adhere to the naming convention.

- [#17018](https://github.com/leanprover/lean4/pull/17018)
  moves `BitVec` results that are purely about bitblasting to `BitVec.Bitblast` to set them apart from the rest of the API a bit.

- [#17030](https://github.com/leanprover/lean4/pull/17030)
  adds `ByteArray.ugetUInt16LE`, `ByteArray.usetUInt16LE`, `ByteArray.ugetUInt64LE` and `ByteArray.usetUInt64LE`, which read and write a little-endian `UInt16` or `UInt64` at an arbitrary byte offset of a `ByteArray` in a single operation. They complement `ByteArray.ugetUInt32LE` and `ByteArray.usetUInt32LE`.

- [#16765](https://github.com/leanprover/lean4/pull/16765)
  adds `ByteArray.replicate`, which creates a byte array filled with a given byte, and `ByteArray.shrink`, which truncates a byte array in place when it is not shared.

- [#16763](https://github.com/leanprover/lean4/pull/16763)
  adds `ByteArray.ugetUInt32LE` and `ByteArray.usetUInt32LE`, which read and write a little-endian `UInt32` at an arbitrary byte offset of a `ByteArray` in a single operation.

- [#17015](https://github.com/leanprover/lean4/pull/17015)
  moves some internal string functions to `Internal`.

- [#16914](https://github.com/leanprover/lean4/pull/16914)
  adds `Float.log1p` and `Float32.log1p`, which compute `log (1 + x)` with good accuracy.

- [#16920](https://github.com/leanprover/lean4/pull/16920)
  fixes a miscompilation in `ShareCommon`.

- [#16759](https://github.com/leanprover/lean4/pull/16759)
  adds `Std.HashSet.markLinear` and `Std.HashSet.Raw.markLinear`, which mark the bucket array backing a hash set so that non-linear uses can be detected with `LEAN_ABORT_ON_NONLINEAR`, like the existing `HashMap.markLinear`.

- [#16859](https://github.com/leanprover/lean4/pull/16859)
  fixes several `Std.Time` bugs:

  * Footer lookups (timestamp and wall-time paths) go through a new `LocalTimeType.applyRule`, which takes only the offset, DST flag and abbreviation from the rule. `findLocalTimeTypeForTimestamp` consults the footer when the transition table is empty (RFC 9636 §3.2).
  * `TZdb.idFromPath` takes every component after the last `zoneinfo` directory, falling back to the last two components.
  * The `OfNat` instance for `Second.Ordinal true` uses the `0..60` range directly instead of widening a wrapped `0..59` value.
  * All `PlainTime.add*`/`sub*` functions go through `addNanoseconds`, which returns the input for a zero offset. This also stops `addMilliseconds` from dropping sub-millisecond digits.
  * The four HTTP-date formats set `allowLeapSeconds`.
  * `GenericFormat.format` for `.only tz` skips the timestamp round trip when the value already has `tz`'s offset.

- [#16833](https://github.com/leanprover/lean4/pull/16833)
  makes `IO.Process.getCurrentDir` return a proper error.

- [#16824](https://github.com/leanprover/lean4/pull/16824)
  fixes a flaky test in `async_http_connection_timeouts.lean` that failed on the TSan job.

- [#16793](https://github.com/leanprover/lean4/pull/16793)
   parse HTTP/1.1 messages incrementally and make the H1 machine total

- [#16792](https://github.com/leanprover/lean4/pull/16792)
  adds the HTTP/1.1 machine operations, body stream helpers and URI helpers that an HTTP client connection needs, and fixes the server to omit content from the error response to a malformed request line that starts with `HEAD`.

- [#16760](https://github.com/leanprover/lean4/pull/16760)
  moves every decision of an HTTP/1.1 server connection into a pure driver, `Std.Http.Server.Driver`, and lowers the per-request overhead of `Std.Http` and `Std.Async`. `for` loops in `Async` and `ContextAsync` over lists, arrays and ranges now run in constant stack space, so long loops whose steps complete synchronously no longer exhaust the stack. A response whose head is not yet written when its exchange is aborted, because its body fails, the request times out or the server shuts down, is now replaced by a `500`, `408` or `503` response with `Connection: close` instead of the connection closing silently.

- [#16756](https://github.com/leanprover/lean4/pull/16756)
  marks some iterator declarations as internal.

- [#16725](https://github.com/leanprover/lean4/pull/16725)
  reverts the recent commit that changed the defeq of `Nat.iterate`.

- [#16724](https://github.com/leanprover/lean4/pull/16724)
  moves `Std.Sat` to `Std.Internal.Sat`.

- [#16720](https://github.com/leanprover/lean4/pull/16720)
  redefines `Nat.iterate` so that its defeq match what mathlib expects.

- [#16718](https://github.com/leanprover/lean4/pull/16718)
  adds `Lean.SourceInfo.getLeading?` and `Lean.Syntax.getLeading?` to core, next to their `getTrailing?` counterparts, and derives `DecidableEq` and `Hashable` for `String.Slice.Subslice`.

- [#16715](https://github.com/leanprover/lean4/pull/16715)
  cleans up the `ShareCommon` API.

- [#16691](https://github.com/leanprover/lean4/pull/16691)
  demotes `UInt8.instDecidableForall` and friends into a `def`.

- [#16577](https://github.com/leanprover/lean4/pull/16577)
  fixes a regression where instance search fails on goals that need `LawfulBEq α` many times, such as `Decidable (op ∈ xs ∧ op ∈ xs ∧ ...)` with twelve `∈` tests over `List Nat`. Search now finds the same small `LawfulBEq` instance for `Nat`, `Int`, `String`, `Char` and `Bool` as before #9741.

- [#16596](https://github.com/leanprover/lean4/pull/16596)
  fixes `UDP.Socket.bind` to port 0 on Linux sometimes returning a port that another live socket already holds, in which case datagrams sent to the new socket could be delivered to the other one instead. Address reuse is still enabled when binding an explicit port.

- [#16592](https://github.com/leanprover/lean4/pull/16592)
  fixes `Body.Stream.readAll` in `ContextAsync` returning a partial body as if it were complete when the context is cancelled around the time the stream ends.

- [#16568](https://github.com/leanprover/lean4/pull/16568)
  fixes six edge cases in the HTTP server's connection handling. A streamed response that pauses longer than `lingeringTimeout` now completes instead of being cut off. A non-2xx answer to `CONNECT` closes the connection instead of serving the client's tunnel bytes as another request. A timeout is reported to `onFailure` once, as "request header timeout" or "request timeout" according to the timeout that ran out. A partial request pipelined behind an answered one is bounded by `headerTimeout` instead of `keepAliveTimeout`. A server that ends the connection after a `Connection: close` or HTTP/1.0 request lingers when the client pipelined more requests. An empty chunk on a `Content-Length: 0` response body no longer fails the connection.

- [#16562](https://github.com/leanprover/lean4/pull/16562)
  makes each HTTP server connection enforce its keep-alive, header and lingering timeouts with one `Std.Async.Watchdog` instead of a new timer on every wait, fixes HTTP/1.1 cases where the server, the client or redirect handling departed from the RFCs, and adds configs for URI size limits.

```

# Tactics

```markdown

- [#16587](https://github.com/leanprover/lean4/pull/16587)
  makes `vcgen` simplify the hypotheses it introduces and replace `x` by `t` in later hypotheses and goals for every equation `x = t` among them. For `decreasing i`, the verification condition is now `i - 1 < i` with the hypothesis `mb = i`, not `(Variant.ofMeasure fun i => i).EvalsBelow (i - 1) mb` with the hypothesis `(Variant.ofMeasure fun i => i).EvalsTo i mb ⊓ inv`. A hypothesis `a ∧ b` now becomes two hypotheses `left : a` and `right : b`.

- [#17174](https://github.com/leanprover/lean4/pull/17174)
  makes the hint shown when `split` fails on a goal that is a conjunction, pair or structure suggest the `constructor` tactic instead of `cases`, which only applies to hypotheses.

- [#17155](https://github.com/leanprover/lean4/pull/17155)
  fixes an issue where the `ext` tactic could result in unassigned metavariables. The tactic is made more strict, committing to rintro all hypotheses after each successful ext lemma application. Closes #16997

- [#16918](https://github.com/leanprover/lean4/pull/16918)
  adds the tactic `refine e` to `sym =>` mode. Like the tactic `refine`, it refines the main goal with the term `e`, and the holes `?x` and `?_` in `e` become new goals. So far, `sym =>` mode could only refine a goal by applying a theorem as a backward rule (`apply`), which cannot express a proof skeleton with holes under binders.

- [#14965](https://github.com/leanprover/lean4/pull/14965)
  fixes `simp` producing a proof with free variables, rejected by the kernel with "declaration has free variables", when the same `match` application occurs in two branches of a `dite`. This also affected the equation lemmas generated for well-founded definitions containing such a term.

- [#17092](https://github.com/leanprover/lean4/pull/17092)
  makes `simp` and `split` instantiate the motive and alternatives of a match equation directly from the `match` they rewrite, instead of unifying them with it. Unifying them was fragile: it type-checks each alternative again, which fails when an alternative has its expected type only after unfolding a definition, e.g. `id : Nat → Nat` in a `match` of type `Formula := Nat → Nat`. `split` and `simp` then left such a `match` in place, and the generation of equation lemmas (and hence `unfold`) looped until it ran out of heartbeats. It was also unnecessary work, as these arguments are known.

- [#17081](https://github.com/leanprover/lean4/pull/17081)
  fixes an issue in the `symm` tactic where when applying a symm lemma it would not synthesize instances or check that all arguments have been solved for. This led to terms containing metavariables. Closes #9997

- [#17066](https://github.com/leanprover/lean4/pull/17066)
  fixes `sym => apply` failures caused by incorrect rule reuse across goals and macro-generated tactics.

- [#17031](https://github.com/leanprover/lean4/pull/17031)
  fixes `sym => apply h` selecting a global declaration when a local hypothesis named `h` shadows it.

- [#16986](https://github.com/leanprover/lean4/pull/16986)
  implements support for stratified EPR in the `epr` tactic. This means it is able to support functions on uninterpreted types if the functions are not able to create an infinite amount of ground terms (e.g. `f : a -> a` would be able to). To bring a problem into this shape it will also attempt to skolemize nested existentials. Additionally, it introduces a new option, `eprRepairStratification`, that attempts to cut out parts of a problem to bring it into this form heuristically. This is helpful as many automatically generated problems are solvable without actually taking all assumptions into account.

- [#16989](https://github.com/leanprover/lean4/pull/16989)
  improves the performance of `grind` E-matching on goals with many hypotheses containing numerals. Matching a ground numeral in a pattern against a different numeral no longer calls `isDefEq`.

- [#16985](https://github.com/leanprover/lean4/pull/16985)
  improves the performance of the `grind` order solver on goals with many terms that have numeric bounds, such as `0 ≤ x` and `x < 4294967296`. The time to process `n` bounded integer variables is now linear in `n` instead of quadratic.

- [#16983](https://github.com/leanprover/lean4/pull/16983)
  improves the performance of the `grind` order solver on goals where many terms are connected to each other, such as goals with many integer variables that have both a lower and an upper numeric bound.

- [#16788](https://github.com/leanprover/lean4/pull/16788)
  fixes `sym => apply` leaving unresolved internal metavariables by returning undetermined theorem arguments as goals.

- [#16835](https://github.com/leanprover/lean4/pull/16835)
  implements full skolemization with skolem functions for the `epr` tactic. This will be useful in future stratified EPR support.

- [#16798](https://github.com/leanprover/lean4/pull/16798)
  adds support for normalizing more boolean substructure in the SymM based NNF converter.

- [#16785](https://github.com/leanprover/lean4/pull/16785)
  fixes `Sym.BackwardRule.apply` leaving metavariable assignments behind when it fails. Unification may assign metavariables of the goal before detecting a mismatch, and `apply` may also reject a successful unification because an instance argument could not be synthesized. In both cases the goal's metavariables stayed assigned, so a caller trying another rule on the same goal (e.g., VCGen) saw a corrupted goal. `apply` now restores the metavariable context whenever it returns `.failed`, as `MVarId.apply` does for each failed attempt.

- [#16773](https://github.com/leanprover/lean4/pull/16773)
  slightly improves `epr` pre-processing by removing universal quantifiers over non-prop sorts that are unused.

- [#16762](https://github.com/leanprover/lean4/pull/16762)
  improves performance of the LRAT checker on RAT steps. It does so by avoiding the compiler issue described in #15328 and switching to a different code path.

- [#16692](https://github.com/leanprover/lean4/pull/16692)
  makes sure `epr` only works with elements that actually occur in either the ground or the quantified hypotheses of the problem. If they do not a model can always be extended by just making an unused element behave like any other used element.

- [#16680](https://github.com/leanprover/lean4/pull/16680)
  fixes `grind` local E-matching theorems built from hypotheses whose preprocessing does not change the proof (e.g., it only unfolds `≠`). Such theorems used the original hypothesis type, so their instances were not normalized as expected: with `backward.grind.normalizer := false`, an instance `c ≠ c` became `¬c = c` instead of `False`. Instances and anchors of local theorems now use the preprocessed type, so anchors in existing `instantiate only [#…]` scripts may change.

- [#16668](https://github.com/leanprover/lean4/pull/16668)
  makes `lia` ignore hypotheses that are irrelevant to linear integer arithmetic, e.g., `h : a = [1, ..., 1000]`, instead of preprocessing them. Use `lia -filterFacts` to process all facts. `lia` also no longer case-splits on `match`-expressions by default; use `lia +splitMatch` to enable it. The same filtering applies to `grind_linarith`, `grind_order`, and `grobner`.

- [#16664](https://github.com/leanprover/lean4/pull/16664)
  makes `grind_pattern` normalize the terms in its `=/=` and `=?=` guards the same way it normalizes patterns. Previously only the patterns were normalized, so a guard written against the source form of a term could fail to match the normalized term `grind` actually sees. For example, the `Sym.simp` normalizer writes `a + b * c` as `b * c + a`, so the guard `s =/= _ + _ * _` did not block that instance.

- [#16663](https://github.com/leanprover/lean4/pull/16663)
  makes `cases` close a goal with a hypothesis that equates two different `String` literals, including when they are nested in constructor applications, such as `h : (1, "c") = (n, "b")`. It failed with `Dependent elimination failed`. It also fixes the generation of equation lemmas for a `match` on such a discriminant, for example `match (1, "c"), s with | (_, "b"), "x" => 1 | _, _ => 2`.

- [#16662](https://github.com/leanprover/lean4/pull/16662)
  extends `grind` and `lia` to infer common linear bounds on `Nat` and `Int` from nested conjunctions and disjunctions without case splitting. For example, both tactics can now prove `x ≤ 3` from `(p ∧ (x = 1 ∨ x = 2)) ∨ x = 3` with `branches := 0`.

- [#16652](https://github.com/leanprover/lean4/pull/16652)
  makes a failing `tactic =>` block in `grind =>`/`sym =>` mode fail when error recovery is off, instead of admitting its goal. So `first` now falls through to the next alternative.

- [#16645](https://github.com/leanprover/lean4/pull/16645)
  makes `cbv` cheaper on every application it evaluates by avoiding a type inference per term when checking whether the application is partial.

- [#16642](https://github.com/leanprover/lean4/pull/16642)
  makes `cbv` beta- and zeta-reduce using `Sym.Simp.beta`/`Sym.Simp.zeta`, avoiding an exponential worst case when re-sharing the reduced term.

- [#16643](https://github.com/leanprover/lean4/pull/16643)
  fixes a `sym.debug` assertion failure in `cbv` when a match is reduced by `reduceRecMatcher?`, and speeds up `cbv` on such matches.

- [#15687](https://github.com/leanprover/lean4/pull/15687)
  makes the result of `unfold f` for a non-recursive definition `f` independent of what was elaborated earlier. Previously, a `match` on a constructor in the unfolded body was reduced only if an earlier tactic such as `fun_cases f`, possibly in another module, happened to have been run. Now `unfold f` never reduces it; proofs that relied on the reduction can do it explicitly, for example with `dsimp -zeta only`.

- [#16451](https://github.com/leanprover/lean4/pull/16451)
  generalizes `Std.WP` from complete lattices to partial orders and states its laws as `Prop` classes. `WP`, `wp` and `Triple` take `[PartialOrder Pred] [PartialOrder EPosts]`, so `vcgen` works with an interpretation whose assertions form only a partial order, such as quantum effects under the Löwner order.

- [#16621](https://github.com/leanprover/lean4/pull/16621)
  fixes `grind` failures with `backward.grind.normalizer := false` and `sym.debug true` on hypotheses such as `∀ x, p x ∨ ¬ q x`. When rewriting `¬ q x` as `q x → False`, the normalizer now uses the maximally shared `False`.

- [#16617](https://github.com/leanprover/lean4/pull/16617)
  fixes `grind` failures with `backward.grind.normalizer := false` when a function is equated to a lambda such as `fun x y => x + y`. The `Sym.simp` normalizer no longer eta-reduces such lambdas into partial applications. It still eta-reduces a lambda whose result is a constant or a variable, such as `fun x => Nat.succ x`.

- [#16618](https://github.com/leanprover/lean4/pull/16618)
  speeds up `nofun`, `nomatch` and `match` with missing cases when a later discriminant refutes the goal by itself. Before, `∀ v : FloatValue, (none : Option FloatValue) ≠ some v := nofun` split `v` and all its fields before reaching `h : none = some v`. It now splits `h` first, and the example goes from 829ms to 1.5ms.

- [#16616](https://github.com/leanprover/lean4/pull/16616)
  fixes `grind`'s `linarith` module treating products with a numeral, such as `2 * c`, as opaque atoms instead of multiples of `c`.

- [#16615](https://github.com/leanprover/lean4/pull/16615)
  fixes `Unknown constant Lean.Grind.CommRing` errors at `@[grind]` attributes with `backward.grind.normalizer := false` in `Init`/`Std` modules that do not import the `grind` ring classes.

- [#16611](https://github.com/leanprover/lean4/pull/16611)
  fixes a regression in the `grind` commutative ring solver where an equality implied by the basis was not propagated when the two sides simplified to the same polynomial up to a common constant factor (e.g., `3 * a` to `3 * p` and `b` to `p`). The regression was exposed by #16525, which changed which basis equation is used to simplify a monomial, and broke a `grind` proof in Mathlib's `Stirling.lean`.

- [#16559](https://github.com/leanprover/lean4/pull/16559)
  adds the `NondetFun.EvalsTo`, `Variant.EvalsTo` and `Variant.EvalsBelow` rewrite lemmas to the `vcgen_simp` set. `vcgen` then states the decrease of a `decreasing` measure as a comparison of measure values: for `decreasing i`, the verification condition is `i < m`, not `(Variant.ofMeasure fun i => i).EvalsBelow i m`.

- [#16600](https://github.com/leanprover/lean4/pull/16600)
  makes the Hoare triple notation `⦃ P ⦄ x ⦃ Q ⦄` report that it needs `import Std.WP` and `open Std.WP` when it is not in scope. Before, a missing `open Std.WP` gave the parse error `unexpected token 'fun'; expected '_' or identifier`, because `⦃` then starts a strict-implicit binder. The PR also makes `vcgen` check the heartbeat limit and interrupts once per goal step.

- [#16594](https://github.com/leanprover/lean4/pull/16594)
  makes `vcgen +jp` prove the code after an inlined `if` only once. When a callee whose body is an `if c then t else e`, an `if h : c then t else e` or a `bif c then t else e` is inlined into `do let v ← callee; rest`, the program becomes `ite c t e >>= fun v => rest`. `vcgen +jp` now proves `rest` once for both branches instead of once per branch; without `+jp`, the verification conditions are unchanged.

- [#16556](https://github.com/leanprover/lean4/pull/16556)
  makes `vcgen +jp` recognize a join point named `__vcgen_jp`, and a join point named `__vcgen_jp` or `__do_jp` with a decimal suffix such as `__vcgen_jp2`. A program of any type, for example in a deep embedding or in the precondition of a specification, can bind such a join point, and `vcgen +jp` proves its code once instead of once per jump. For example, a deep embedding can specify `seq (ite x c₁ c₂) c₃` with the precondition

- [#16569](https://github.com/leanprover/lean4/pull/16569)
  makes `vcgen` check a `return` inside a loop against the code after the loop, so that a loop invariant no longer describes the states in which the loop returns. For example, `vcgen [findZero] with finish` now proves `⦃True⦄ findZero xs ⦃fun r => r < xs.size ∧ xs[r]! = 0; fun e => e = "no zero"⦄` for

- [#16428](https://github.com/leanprover/lean4/pull/16428)
  makes the info view show the goals of `vcgen` and reports errors in its `invariants` alternatives.

- [#16574](https://github.com/leanprover/lean4/pull/16574)
  makes `split` take time linear in the length of an `else if` chain. It used to take exponential time, and to fail with "maximum number of steps exceeded" on chains with 14 or more `if`s.

- [#16250](https://github.com/leanprover/lean4/pull/16250)
  makes `grind` case-split on a `check` guard of the form `¬p`, such as `check l ≠ []` in a `grind_pattern`. The guarded theorem instance then fires in the branch where the guard holds.

- [#16412](https://github.com/leanprover/lean4/pull/16412)
  makes `vcgen +jp` state the part of the join-point arguments that all jumps agree on above the disjunction over the jumps. For the jumps `if c then modify (fun s => { s with pc := s.pc + 4, r := s.r + 1 }) else modify (fun s => { s with pc := s.pc + 4, r := s.r + 2 })`, the join hypothesis is now

- [#16411](https://github.com/leanprover/lean4/pull/16411)
  makes `vcgen` split an `if`, `bif` or `match` in the precondition or on the right-hand side of an entailment, as it already does for programs. A later `match` on the same local reduces with the equation of the branch instead of splitting again. For example, `vcgen` alone now proves

```

# Compiler

```markdown

- [#16966](https://github.com/leanprover/lean4/pull/16966)
  speeds up interpreted code after an import by recording the callee's module on every IR call site, reducing Mathlib build instructions by 2.7% and wall-clock time by 3.3%.

- [#17140](https://github.com/leanprover/lean4/pull/17140)
  makes use of the new compiler support for borrow annotations on `@[export]` functions. We annotate all `@[export]` functions that seem like they may be called frequently with borrow annotations where possible, this slightly reduces ref count pressure.

- [#17134](https://github.com/leanprover/lean4/pull/17134)
  fixes some more specialization key collisions. These should be non-issues in practice but are theoretically reachable at them moment.

- [#17114](https://github.com/leanprover/lean4/pull/17114)
  makes borrow annotations on `@[export]` declarations a hard error by default. There are two ways to handle them:
  1. set `compiler.exportBorrowAnnotation` to `true` which will allow them and error if borrow inference forces them to be different than annotated, for example due to tail calls
  2. set `compiler.ignoreBorrowAnnotation` to `true`, which will drop all borrow annotations. This might be useful if there are borrow annotations introduced into your type e.g. through a type alias that you didn't intend to be introduced.

- [#17055](https://github.com/leanprover/lean4/pull/17055)
  fixes a few `@[computed_fields]` special cases and also prevents `@[computed_fields]` from being `specializ`-ed or `macro_inline`-ed.

- [#17045](https://github.com/leanprover/lean4/pull/17045)
  fixes the handling of underapplied matcher arms in `ToLCNF` conversion. We expect this to bug to not affect practical users as matcher arms don't usually occur in an underapplied fashion.

- [#16240](https://github.com/leanprover/lean4/pull/16240)
  replaces GMP and the built-in `mpz`/`mpn` implementation of big `Nat` and `Int` arithmetic with an implementation written in Lean, and proves it correct. Lean no longer needs GMP to build or run.

- [#17024](https://github.com/leanprover/lean4/pull/17024)
  fixes a bug in the LCNF specialization cache that lead to incorrect sharing of specialization across call sites.

- [#17010](https://github.com/leanprover/lean4/pull/17010)
  makes `ByteArray.copySlice` not abort on bignum inputs and instead clamp as expected.

- [#17006](https://github.com/leanprover/lean4/pull/17006)
  releases freed memory before kernel checks in comparator. Towards this it introduced `Runtime.releaseFreeMemory` which encourages the allocator to return free memory on the calling thread to the OS at this moment.

- [#16832](https://github.com/leanprover/lean4/pull/16832)
  makes `ST.Ref.get` and `ST.Ref.take` on an emptied single-threaded reference fail with an internal panic, like `ST.Ref.swap` already does.

- [#16624](https://github.com/leanprover/lean4/pull/16624)
  fixes some FFI misalignment.

- [#16545](https://github.com/leanprover/lean4/pull/16545)
  makes out of bounds accesses to scalar arrays (`ByteArray` and `FloatArray`) panic properly.

- [#13254](https://github.com/leanprover/lean4/pull/13254)
  skips acquiring the mutex in `deactivate_task` for already finished tasks. We detect a task that is finished by checking whether `m_value` is set. Crucially, this requires a task to *always* do its `m_imp` cleanup *before* setting `m_value` as the two can otherwise race.

- [#16551](https://github.com/leanprover/lean4/pull/16551)
  fixes an out of bounds memory leak in the panic path of lean_array_get_borrowed.

- [#16549](https://github.com/leanprover/lean4/pull/16549)
  ensures that setting the stack space to absurdly large values saturates it at the maximum size instead of overflowing to a small size.

```

# Pretty Printing

```markdown

- [#15330](https://github.com/leanprover/lean4/pull/15330)
  fixes a pretty printing bug where instance binder names that are used in later binders of `fun` notation were not being included, which affected the correctness of output when `pp.funBinderTypes` was enabled.

- [#17120](https://github.com/leanprover/lean4/pull/17120)
  fixes an issue in the delaborator where local variables would not be pretty printed with `@`, even if it was needed to block implicit argument insertion (closes #15035). It also fixes an issue where when delaborating applications, it would do potentially expensive reductions to determine whether the type had any trailing implicit/outParam/autoParam arguments; while this may still be expensive, it now stops after a fixed number of delta reductions (currently this is hard coded as 50). Exceeding the threshold triggers conservatively using `@` mode to print the application.

- [#17119](https://github.com/leanprover/lean4/pull/17119)
  modifies the pi type delaborator to make use of `(x : X := v)` notation for optparams and autoparams, like in the signature delaborator.

```

# Documentation

```markdown

- [#16576](https://github.com/leanprover/lean4/pull/16576)
  fixes some documentation for `EStateM`. It currently claims that `EstateM` is equivalent to `ExceptT ε (StateM σ)`. However, this is the type of monads that can't change their state on exception, but `EStateM ε σ` can.

```

# Server

```markdown

- [#17146](https://github.com/leanprover/lean4/pull/17146)
  fixes a rare bug where the language server could crash when trying to read a truncated message from the file worker.

- [#17136](https://github.com/leanprover/lean4/pull/17136)
  makes the language server cancel kernel checking and other work done after the body of a definition when an edit that leaves the body unchanged, such as whitespace after the proof, produces a new version of the declaration. Before, each such edit started that work again while the work for the older versions kept running.

- [#17135](https://github.com/leanprover/lean4/pull/17135)
  makes the language server reuse the result of an unchanged tactic that failed, as it already does for one that succeeded. Before, each edit below a slow failing tactic, such as one that runs into the heartbeat limit, ran it again, with the runs of successive document versions queued one after another.

- [#16962](https://github.com/leanprover/lean4/pull/16962)
  fixes invalid JSON in `textDocument/completion` responses for completion items whose `newText` contains `"`, `\` or a control character.

- [#15218](https://github.com/leanprover/lean4/pull/15218)
  adds an extensible code formatter with formatting rules for all stable syntax declared in Lean core.

```

# Lake

```markdown

- [#17230](https://github.com/leanprover/lean4/pull/17230)
  makes comparator error out when `-d` or `-f` are passed as they cannot be processed by the MacOS sandbox at the moment.

- [#17195](https://github.com/leanprover/lean4/pull/17195)
  eliminates the repetition of logs from import analysis (e.g., from `requiresModuleSystem`) in downstream jobs.

- [#17188](https://github.com/leanprover/lean4/pull/17188)
  introduces support for running external comparer systems (i.e. tools that check whether statements match) to `lake comparator`. Furthermore, it runs `con-leche`'s compare system as part of `--paranoid`.

- [#17094](https://github.com/leanprover/lean4/pull/17094)
  sorts the modules reads through a glob, so that the order is platform-independent (i.e., not based on the what the file system returns).

- [#17063](https://github.com/leanprover/lean4/pull/17063)
  fixes a Lake performance problem with parsing large mappings files. by ensuring the cache input-to-outputs map is modified linearly.

- [#17023](https://github.com/leanprover/lean4/pull/17023)
  adds a `--max-transfers` option to Lake cache commands which controls the `--parallel-max` of `curl`. The default is 100, which is double `curl`'s default of 50, but importantly within the constraints of macOS's default file descriptor limit of 256.

- [#17148](https://github.com/leanprover/lean4/pull/17148)
  introduces additional hardening for comparator when it is executed as a privileged user. The usage instructions already warn that it is unsafe in this configuration but not everyone seems to read these.

- [#16740](https://github.com/leanprover/lean4/pull/16740)
  adds the option `--sandbox` and the environment variable `LAKE_SANDBOX=1`, which make every Lake command that loads the package configuration run inside the sandbox of `lake check` (`bwrap` on Linux, Seatbelt on macOS), since loading a configuration, building and running scripts all may execute code from the package and its dependencies. The home and temporary directories are hidden, only `.lake` and a Lake cache separate from the regular one are writable, the environment is reduced to an allowlist, and only dependency resolution and `lake update` have a network. `--inadvisably-no-sandbox` or `LAKE_INADVISABLY_NO_SANDBOX=1` disables the sandbox and takes precedence over both.

- [#17007](https://github.com/leanprover/lean4/pull/17007)
  makes `lake check` (and other users of `dumpEnv`) export all constants by default. There should be no reason to ignore names marked as internal unless explicitly advised by the caller. Furthermore, the PR also makes lean4export not export `DefinitionSafety.partial` safe declarations (not related to `partial def`) by default as they are essentially `DefinitionSafety.unsafe`-like.

- [#16739](https://github.com/leanprover/lean4/pull/16739)
  adds a sandbox for `lake check` and `lake comparator` on macOS, based on Seatbelt (`sandbox-exec`). Previously, the commands had a sandbox only on Linux and could be run elsewhere only with `--inadvisably-no-sandbox`.

- [#16951](https://github.com/leanprover/lean4/pull/16951)
  makes `lake cache put` and `lake cache put-staged` skip the artifacts that already exist in the bucket. Artifact uploads send `If-None-Match: *`. If the artifact already exists in the bucket, the bucket answers 412 (Precondition Failed) or 409 (Conflict). Lake logs this response and counts the artifact as uploaded. Artifact names are content hashes, so an existing artifact has the correct contents.

- [#16950](https://github.com/leanprover/lean4/pull/16950)
  lets Lake upload to the cache with temporary credentials (for example, AWS STS or Cloudflare R2 temporary credentials). Such credentials include a session token. The new environment variable `LAKE_CACHE_SESSION_TOKEN` sets this token. Lake sends the token in the `x-amz-security-token` header of each upload: the single-file upload and the batch upload. `curl --aws-sigv4` includes this header in the request signature, as temporary credentials require.

- [#13519](https://github.com/leanprover/lean4/pull/13519)
  refactors `Lake.BuildTrace.inputs`  into a `List` in reverse order. Profiling indicated that significant time in a no-op build was spent copying the `inputs` array (due to its use across threads). A `List` avoids this cost.

- [#16903](https://github.com/leanprover/lean4/pull/16903)
  temporarily stops bundling the lean4lean and nanoda checkers with release toolchains, and `lake check --paranoid` and `lake comparator --paranoid` no longer run them. They are disabled until they have caught up with the kernel renovation (#14977); con-leche, con-ron and `leanchecker-paranoid` are still bundled and run.

- [#16518](https://github.com/leanprover/lean4/pull/16518)
  fixes a "missing data file for module" error that the language server reported when opening a file while the Lake artifact cache was in use. The error occurred when a dependency of the file imported another module privately and there were no suitable oleans in the build directory from a e.g. a prior non-cached build.

```

# Other

```markdown

- [#17160](https://github.com/leanprover/lean4/pull/17160)
  makes `leanchecker --from-export` accept declarations that use `Quot.lift`, `Quot.mk` or `Quot.ind` without referring to `Quot` itself, such as `theorem a_append (h : ∀ a b : Nat, a = b → a + 1 = b + 1) : Quot.lift (· + 1) h (Quot.mk Eq 4) = 5 := rfl`, which it rejected with "unknown constant 'Quot.lift'" depending on the declaration's name.

- [#17141](https://github.com/leanprover/lean4/pull/17141)
  fixes `#print axioms` under-reporting the axioms of imported declarations whose dependencies run through a cycle, such as mutual inductive types, when `lake collect-axioms` collects several declarations in one request.

- [#17107](https://github.com/leanprover/lean4/pull/17107)
  makes `leanexport` print large `Nat` literals in subquadratic time and without extra memory. Since #17028, a literal beyond 64 bits was printed one digit at a time while keeping a copy of the number per digit alive, so its cost grew quadratically in time and memory: a literal with a million digits exhausted 50 GB.

- [#17104](https://github.com/leanprover/lean4/pull/17104)
  makes the export file reader behind `leanchecker --from-export` and `lake check` read long `natVal` literals in subquadratic time. Developments that encode data as large `Nat` literals produce literals of a megabyte and more, which the reader read in time quadratic in their length; a literal with 10⁶ digits took half a minute, one with 10⁷ digits did not finish within an hour.

- [#17084](https://github.com/leanprover/lean4/pull/17084)
  makes `Lean.Level` fields also read inline in the kernel, just like previous `Lean.Expr` ones.

- [#17028](https://github.com/leanprover/lean4/pull/17028)
  makes `leanexport` write its NDJSON lines directly as bytes from the line records, instead of building a `Lean.Json` value per line and printing it. The output is byte-identical; exporting is about 1.4–1.55× faster in wall-clock time, and exporting and then reading an export with the scanner from #16946 is about 1.8–2.1× faster than before #16946.

- [#16946](https://github.com/leanprover/lean4/pull/16946)
  replaces the line parsing of `LeanExport.parseStream`, the export reader behind `leanchecker --from-export`, `lake check --from-export` and `lake comparator`, with a byte scanner that is proved to accept exactly the lines that are standard JSON texts whose value the export format's schema decodes. Malformed lines that the reader used to accept or decode leniently are now rejected, error messages carry the line number, and reading an export takes about a fifth of the instructions and half the memory.

- [#16961](https://github.com/leanprover/lean4/pull/16961)
  makes `.olean` files independent of the directory a package is built in when a module produces linter warnings. Previously, the warnings stored for `lake lint` embedded the absolute path of the source file. `lake lint` now also reports the current location of the source file after a project is moved, instead of the location at build time.

- [#16915](https://github.com/leanprover/lean4/pull/16915)
  updates bundled Lean Beam with improved diagnostic handling, speculative command checks, and toolchain setup.

- [#16894](https://github.com/leanprover/lean4/pull/16894)
  makes `Kernel.Environment.replay` (and thus `leanchecker`) treat constants marked `unsafe` or `partial` as absent from the replayed constants. Previously they were only skipped, so a safe inductive type could list a constructor marked `unsafe` whose stored content was never compared with the constructor the kernel generates, and a recursor marked `unsafe` likewise escaped comparison. Now such a constructor is reported as missing, and such a recursor is ignored like any omitted recursor.

- [#16737](https://github.com/leanprover/lean4/pull/16737)
  makes loading a truncated `.olean` file fail with an error message instead of reading beyond the end of the file.

- [#16717](https://github.com/leanprover/lean4/pull/16717)
  makes `Kernel.Environment.replay` (and thus `leanchecker`) reject an inductive type whose `all` or `ctors` field names something other than a stored inductive type or constructor, or whose `all` field does not contain the type itself, with an error instead of a panic. It also rejects stored inductive type metadata (such as `numIndices` or `isRec`) that differs from what the kernel generates.

- [#16677](https://github.com/leanprover/lean4/pull/16677)
  makes `leanchecker` reject `.olean` files whose constant name table does not match the names of the stored constants. Previously, a recursor, constructor or quotient entry stored under a different key was never compared against the kernel-generated declaration.

- [#16623](https://github.com/leanprover/lean4/pull/16623)
  stops a `module` from exporting constants such as `foo.eq_1` when they were realized only inside a proof, so that such proofs no longer trigger downstream rebuilds. Importing modules realize these constants again on demand.

```
