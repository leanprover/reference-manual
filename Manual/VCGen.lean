/-
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Sebastian Graf
-/

import VersoManual

import Manual.Meta
import Manual.Papers

import Std.WP
import Std.Tactic.Do

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Verso.Code.External (lit)

set_option pp.rawOnError true

set_option verso.docstring.allowMissing true

set_option linter.unusedVariables false

set_option linter.typography.quotes true
set_option linter.typography.dashes true

set_option experimental.vcgen true

open Manual (comment)

open Std.WP Lean.Order

#doc (Manual) "The `vcgen` tactic" =>
%%%
tag := "vcgen-tactic"
%%%

:::tutorials
 * {ref "vcgen-tactic-tutorial" (remote := "tutorials")}[Verifying Imperative Programs Using `vcgen`]
:::

The {tactic}`vcgen` tactic implements a _verification condition generator_:
It breaks down a goal involving a program, for example one written using Lean's imperative {keywordOf Lean.Parser.Term.do}`do` notation, into a number of smaller {tech}_verification conditions_ ({deftech}[VCs]) that are sufficient to prove the goal.
In addition to a reference that describes the use of {tactic}`vcgen`, this chapter includes a {ref "vcgen-tactic-tutorial" (remote := "tutorials")}[tutorial] that can be read independently of the reference.

In order to use the {tactic}`vcgen` tactic, {module}`Std.WP` and {module}`Std.Tactic.Do` must be imported and the namespaces {namespace}`Std.WP` and {namespace}`Lean.Order` must be opened.
The dependency on {namespace}`Lean.Order` is a temporary measure: this namespace holds the {ref "partial-fixpoint-theory"}[order theory behind {keywordOf Lean.Parser.Command.declaration}`partial_fixpoint`], which is yet to move into {namespace}`Std`.


:::syntax tactic (title := "Verification Condition Generation")
```grammar
vcgen $cfg:optConfig $[[$x,*]]?
  $[until $_]?
  $[invariants $inv*]?
  $[simp [$_,*]]?
  $[with $_]?
```

Generates {tech}[verification conditions] for the current goal.

The {keywordOf Lean.Parser.Tactic.vcgen}`until` clause stops verification condition generation at the first goal that matches the provided pattern.
The {keywordOf Lean.Parser.Tactic.vcgen}`invariants` clause allows {tech}[loop invariants] to be specified.
These invariants are used during verification condition generation and can inform the simplification and automation passes.
By default, all the hypotheses that {tactic}`vcgen` introduces, the program's intermediate states, and the resulting verification conditions are simplified according to the {attr}`vcgen_simp` set.
It also splits conjunctions into separate hypotheses and substitutes equations of the form `x = t` when `x` occurs only in the goal and not in other hypotheses.
The {keywordOf Lean.Parser.Tactic.vcgen}`simp` clause adds further theorems.
Simplification can be switched off by setting the {name Lean.Elab.Tactic.Do.VCGen.Config.simp}`simp` flag to {lean}`false`.
Because {tactic}`vcgen` shares much of its implementation with {tactic}`grind`, the {keywordOf Lean.Parser.Tactic.vcgen}`with` clause allows either an {ref "grind-interactive"}`interactive `grind` tactic` or an ordinary tactic to be applied in all generated verification conditions.

```lean -show
-- Ground terms in verification conditions are evaluated by default
-- and `-simp` switches the simplification off.
def groundTest (s : String) : Id Nat :=
  pure (if s = "x" then 1 else 0)

theorem groundTest_spec :
    ⦃True⦄ groundTest "y" ⦃fun r => r = 0⦄ := by
  vcgen [groundTest]

/--
error: unsolved goals
case vc1
⊢ (if "y" = "x" then 1 else 0) = 0
-/
#guard_msgs in
theorem groundTest_spec' :
    ⦃True⦄ groundTest "y" ⦃fun r => r = 0⦄ := by
  vcgen -simp [groundTest]
```

```lean -show
-- An introduced equation `x = t` rewrites `x` to `t` in the goal when no other hypothesis
-- mentions `x`. Here, `x✝ + 1 = 5` becomes `3 + 1 = 5`, which simplifies to `False`.
def eqTest (n : Nat) : Id Nat := pure (n + 1)

/--
error: unsolved goals
case vc1
x✝ : Nat
a✝ : x✝ = 3
⊢ False
-/
#guard_msgs in
example : ∀ (x : Nat), x = 3 → ⦃True⦄ eqTest x ⦃fun r => r = 5⦄ := by
  vcgen [eqTest]

-- The hypothesis `2 < x✝` mentions `x✝`, so the goal keeps `x✝`.
/--
error: unsolved goals
case vc1
x✝ : Nat
a✝¹ : 2 < x✝
a✝ : x✝ = 3
⊢ x✝ + 1 = 5
-/
#guard_msgs in
example : ∀ (x : Nat), x > 2 → x = 3 → ⦃True⦄ eqTest x ⦃fun r => r = 5⦄ := by
  vcgen [eqTest]
```
:::

# Overview

The workflow of {tactic}`vcgen` consists of the following:

1. Programs are re-interpreted according to a {tech}[predicate transformer semantics].
   An instance of {name}`WP` for the program type determines the interpretation.
   The program type can be a monadic computation, such as a {keywordOf Lean.Parser.Term.do}`do`-block in {lean}`StateM Nat`.
   Non-monadic types, such as the syntax trees of a small imperative language, are also supported.
   Each program is interpreted as a mapping from arbitrary {tech}[postconditions] to the {tech}[weakest precondition] that would ensure the postcondition.
   This step is invisible to most users, but library authors who want to enable their program types to work with {tactic}`vcgen` need to understand it.
2. Programs are composed from smaller programs.
   Each part of a program, such as a statement in a {keywordOf Lean.Parser.Term.do}`do`-block, is associated with a predicate transformer, and there are general-purpose rules for combining these parts with sequencing and control-flow operators.
   A statement with its pre- and postconditions is called a {tech}_Hoare triple_.
   In a program, the postcondition of each statement should suffice to prove the precondition of the next one, and loops require a specified {deftech}_loop invariant_, which is a statement that must be true at the beginning of the loop and at the end of each iteration.
   Designated {tech}_specification lemmas_ associate functions with Hoare triples that specify them.
3. Applying the weakest-precondition semantics of a program to a desired proof goal results in the precondition that must hold in order to prove the goal.
   The remaining {tech (key := "entails")}[entailments] between assertions, such as a proof that the postcondition of one statement implies the precondition of the next, contain no weakest preconditions and become new subgoals.
   These subgoals are called the {deftech}_verification conditions_.
   Loop invariants that the user supplies become separate subgoals.
   The {tactic}`vcgen` tactic performs this transformation, replacing the goal with its verification conditions.
   During this transformation, {tactic}`vcgen` uses specification lemmas to discharge proofs about individual statements.
4. After supplying loop invariants, many verification conditions can in practice be discharged automatically.
   Those that cannot are ordinary Lean goals, provable with ordinary Lean tactics or with the {tactic}`grind`-mode step of the {keywordOf Lean.Parser.Tactic.vcgen}`with` clause.


# Predicate Transformers

A {deftech}_predicate transformer semantics_ is an interpretation of programs as functions from predicates to predicates, rather than values to values.
A {deftech}_postcondition_ is an assertion that holds after running a program, while a {deftech}_precondition_ is an assertion that must hold prior to running the program in order for the postcondition to be guaranteed to hold.

The predicate transformer semantics used by {tactic}`vcgen` transforms postconditions into the {deftech}_weakest preconditions_ under which the program will ensure the postcondition.
An assertion $`P` is weaker than $`P'` if, in all states, $`P'` suffices to prove $`P`, but $`P` does not suffice to prove $`P'`.
Logically equivalent assertions are considered to be equal.

The predicates in question can be stateful: they can mention the program's current state.
Furthermore, postconditions can relate the return value and any exceptions thrown by the program to the final state.
Each program type that can be used with {tactic}`vcgen` is assigned an assertion type and an exception postcondition type by an instance of {name}`WP`.
For a state monad such as {lean}`StateM Nat`, an assertion is a predicate on the state, of type {lean}`Nat → Prop`.
A postcondition additionally takes the return value as its first argument, and the exception postcondition includes an assertion for each exception that the program can throw.


## Assertions and Logic
%%%
tag := "vcgen-entailment"
%%%

The predicate transformer semantics of programs is based on a logic in which propositions may mention the program's state.
Here, “state” refers not only to mutable state, but also to read-only values such as those that are provided via {name}`ReaderT`.
Different program types have different assertion types.
{tactic}`vcgen` requires only that an assertion type has an associated notion of entailment.
An assertion $`P` {deftech}_entails_ an assertion $`Q` if $`Q` holds in every situation in which $`P` holds.
The notion of “situation” is specific to the assertion type; if assertions may mention the current state, then entailment quantifies over all states.
Entailment of assertions is always a {lean}`Prop`, regardless of the assertion type.

:::leanSection
```lean -show
variable (Assert : Sort u) [PartialOrder Assert] {P Q : Assert}
```

{tech (key := "entails")}[Entailment] for an assertion type is specified by an instance of {name}`PartialOrder`.
Specifically, “{lean}`P` entails {lean}`Q`” is represented by {lean}`P ⊑ Q`.
Because partial orders are antisymmetric, mutual entailment implies equality, so if {lean}`P ⊑ Q` and {lean}`Q ⊑ P` then {lean}`P = Q`.
:::

{docstring PartialOrder}

::::paragraph

A number of {name}`PartialOrder` instances are provided by default and can be used as building blocks.
: Propositions

  :::leanSection
  ```lean -show
  variable (P Q : Prop)
  ```
  {lean}`P ⊑ Q` means {lean}`P → Q`.
  :::

: {name}`Unit`

  {lean}`() ⊑ ()` is just {name}`True`.

: Pairs

  :::leanSection
  ```lean -show
  variable (a b : α) (x y : β) [PartialOrder α] [PartialOrder β]
  ```
  Partial orders of pairs are defined component-wise.
  {lean}`(a, x) ⊑ (b, y)` if {lean}`a ⊑ b` and {lean}`x ⊑ y`.
  :::

: Functions and Predicates

  :::leanSection
  ```lean -show
  variable (P Q : α → Prop) (β : α → Sort u) (f g : (x : α) → β x) [∀ x, PartialOrder (β x)]
  ```
  Partial orders of functions and predicates are given by universal quantification over the domain.
  For predicates over {lean}`α`, {lean}`P ⊑ Q` when {lean}`∀ x : α, P x ⊑ Q x`.
  For functions, {lean}`f ⊑ g` when {lean}`∀ x, f x ⊑ g x`.
  :::

::::

:::example "Entailment at Different Assertion Types"
```imports -show
import Std.WP
import Std.Tactic.Do
```
```lean -show
open Std.WP Lean.Order
```
At {lean}`Prop`, {tech (key := "entails")}[entailment] is implication:
```lean
example (P Q : Prop) : (P ⊑ Q) = (P → Q) := rfl
```
At a state predicate type, entailment is implication at every state:
```lean
example (f g : Nat → Prop) :
    (f ⊑ g) = ∀ n, f n → g n := rfl
```
Entailment of pairs is conjunction of entailments:
```lean
example (f₁ f₂ : Nat → Prop) (g₁ g₂ : Bool → Prop) :
    ((f₁, g₁) ⊑ (f₂, g₂)) = ((f₁ ⊑ f₂) ∧ (g₁ ⊑ g₂)) := rfl
```
A concrete entailment between state predicates can be proved by unfolding the entailment order and reasoning about each state:
```lean
def Positive : Nat → Prop := fun n => 0 < n
def AtLeastTwo : Nat → Prop := fun n => 2 ≤ n

example : AtLeastTwo ⊑ Positive := by
  simp [PartialOrder.rel, AtLeastTwo, Positive]
  intro x h
  grind
```
:::

### Assertion Lattices
%%%
tag := "vcgen-assertion-lattices"
%%%

While {tactic}`vcgen` can be used with assertion languages that only have {tech (key:="entails")}[entailment], pure partial orders are not particularly expressive.
Most verification tasks require a richer assertion type.
Many of the remaining logical connectives can be enabled by providing a {name}`CompleteLattice` instance that extends the {name}`PartialOrder`.

{docstring CompleteLattice}

::::leanSection
```lean -show
variable {α : Type u} {P : α → Prop}
```
:::paragraph
The lattice structure provides the logical vocabulary of assertions:

* The order relation {name Lean.Order.PartialOrder.rel}`⊑` is {tech (key := "entails")}[entailment].
* The meet {name Lean.Order.meet}`⊓` is conjunction and the join {name Lean.Order.join}`⊔` is disjunction.
* The top element {name Lean.Order.top}`⊤` is the trivial assertion and the bottom element {name Lean.Order.bot}`⊥` is the absurd assertion.
* The indexed supremum {name Lean.Order.iSup}`⨆` is existential quantification and the indexed infimum {name Lean.Order.iInf}`⨅` is universal quantification.
  Their notation resembles that of ordinary quantifiers; for example, {lean}`⨆ x : α, P x` asserts the existence of something that satisfies {lean}`P`.
* The Heyting implication {name Lean.Order.himp}`⇨` is implication internal to the assertion language.
:::
::::

:::leanSection
```lean -show
universe u
variable {Pred : Type u} [CompleteLattice Pred] {P Q : Pred}
```
The difference between {tech (key := "entails")}[entailment] and implication is that entailment is a statement in Lean's logic, while implication is internal to the assertion language: for assertions {lean}`P` and {lean}`Q`, {lean}`P ⊑ Q` is a {lean}`Prop` while {lean}`P ⇨ Q` is again an assertion.
:::

{module}`Std.WP` comes with {name}`CompleteLattice` instances for {lean}`Prop`, {lean}`Unit`, function types, and pairs.
The lattice operations on {lean}`Prop` coincide with the ordinary logical connectives, with {tech (key := "entails")}[entailment] being implication.
The lattice operations on a function type such as {lean}`Nat → Prop` operate pointwise, so entailment of state predicates is universally-quantified implication.
The lattice operations on a pair such as {lean}`(Nat → Prop) × (Bool → Prop)` operate component-wise, so entailment of paired predicates is the conjunction of entailments of the component predicates.

::::leanSection
```lean -show
universe u
variable {P : Prop} {Pred : Type u} [CompleteLattice Pred]
```
Ordinary propositions that do not mention the state can be embedded into any assertion lattice with {deftech}[corner brackets].
This is written with the syntax {lean (type := "Pred")}`⌜P⌝`, which is notation for {name}`Lean.Order.CompleteLattice.ofProp`.
:::syntax term (title := "Embedding Propositions") (namespace := Lean.Order)
```grammar
⌜$_:term⌝
```
{includeDocstring Lean.Order.CompleteLattice.ofProp}
:::
::::

{docstring Lean.Order.CompleteLattice.ofProp}

:::leanSection
```lean -show
universe u
variable {p : Prop} {n k : Nat} {Pred : Type u} [CompleteLattice Pred]
```
An assertion of the form {lean (type := "Pred")}`⌜p⌝` is {deftech (key := "pure assertion")}_pure_: its truth is independent of the state.
At the assertion type {lean}`Prop`, {lean (type := "Prop")}`⌜p⌝` is the proposition {lean}`p` itself, and at a state predicate type such as {lean}`Nat → Prop`, it is the constant predicate {lean (type := "Nat → Prop")}`fun _ => p`.
Specifications for a concrete monad can therefore state propositions directly, as in {lean (type := "Nat → Prop")}`fun s => s = n`.
Corner brackets are necessary when the assertion type is abstract, as in a specification that quantifies over a monad and its assertion type {lean}`Pred`.
In this case, a proposition such as {lean}`n = k` is not an assertion, but {lean (type := "Pred")}`⌜n = k⌝` embeds it into {lean}`Pred`.
The {ref "vcgen-monad-polymorphic" (domain := Manual.examples)}[monad-polymorphic example] at the end of this chapter uses corner brackets for this reason.
{tactic}`vcgen` moves pure preconditions into the ordinary Lean context, where they become hypotheses of the verification conditions.
:::

:::example "Assertions for State Monads"
```imports -show
import Std.WP
import Std.Tactic.Do
```
```lean -show
open Std.WP Lean.Order

set_option experimental.vcgen true

```
The predicate {name}`ItIsSecret` expresses that a state of type {name}`String` is {lean}`"secret"`:
```lean
def ItIsSecret : String → Prop := fun s => s = "secret"
```
Entailment between such assertions is pointwise implication:
```lean
example : ItIsSecret ⊑ (⌜True⌝ : String → Prop) := by
  simp [ItIsSecret, PartialOrder.rel]
```
:::

## Exception Postconditions

A postcondition for successful termination is a function from the return value to an assertion.
Programs that can throw exceptions additionally require an {deftech}_exception postcondition_ that asserts what holds when the program throws an exception.
The exception postcondition type of a given monad is determined by its {name}`WP` instance.

For example, the {name}`WP` instance for {lean}`ExceptT String (StateM Nat) Bool` determines {lean}`Nat → Prop` as the assertion type, hence {lean}`Bool → Nat → Prop` as the postcondition type, and {lean}`String → Nat → Prop` as the exception postcondition type.
A monad without exceptions has the exception postcondition type {name}`Unit`.
:::leanSection
```lean -show
universe u
variable {Pred EPred ε : Type u} [PartialOrder Pred] [PartialOrder EPred]
```
For a base monad with assertion type {lean}`Pred` and exception postcondition type {lean}`EPred`, an exception layer such as {lean}`ExceptT ε` contributes one more exception postcondition, which gives the type {lean}`(ε → Pred) × EPred`.
:::
Since unit and pair types come with {name}`PartialOrder` instances, these “stacks” of exception postconditions are automatically assertion types as well.
The {name}`WP` instances for monad transformers ensure that stacks of monad transformers have corresponding exception postcondition stacks.

:::syntax term (title := "Exception Postcondition Stacks") (namespace := Std.WP)
The notation `EStack⟨e₁, e₂, ...⟩` abbreviates the type of exception postcondition stack `e₁ × (e₂ × (... × Unit))`, and the notation `estack⟨v₁, v₂, ...⟩` builds a value `(v₁, v₂, ..., ())` of such a stack.
```grammar
EStack⟨$_,*⟩
```
```grammar
estack⟨$_,*⟩
```
:::

:::leanSection
```lean -show
universe u v
variable {m : Type u → Type v} [Monad m] {Pred EPred : Type u} [PartialOrder Pred] [CompleteLattice EPred] [MonadicWP m Pred EPred] [MonadicWP.IsLaxDistrib m] {P : Pred} {α : Type u} {prog : m α} {Q' : α → Pred}
```
Specifications for programs that might throw exceptions come in two varieties. The {deftech}_total correctness interpretation_ {lean}`⦃P⦄ prog ⦃Q'⦄` asserts that, given {lean}`P` holds, then {lean}`prog` terminates normally _and_ {lean}`Q'` holds for the result. The {deftech}_partial correctness interpretation_ {lean}`⦃P⦄ prog ⦃Q'; ⊤⦄` asserts that, given {lean}`P` holds, and _if_ {lean}`prog` terminates normally _then_ {lean}`Q'` holds for the result.
A triple without an explicit exception postcondition carries the bottom assertion {lean}`(⊥ : EPred)` and thus has the total interpretation; between {lean (type := "EPred")}`⊥` and {lean (type := "EPred")}`⊤`, the exception postcondition expresses a spectrum of correctness properties.
:::

## Predicate Transformers

```lean -show
universe u v w
variable {Pred : Type u} {EPred : Type v} {α : Type w} [PartialOrder Pred] [PartialOrder EPred]
```

A predicate transformer is a function from postconditions into assertions that describe preconditions.

{docstring Lean.Order.PredTrans}

:::leanSection
```lean -show
variable {x y : PredTrans Pred EPred α} {post post' : α → Pred} {epost epost' : EPred}
```
The partial order on predicate transformers is inherited pointwise from the assertion order: {lean}`x ⊑ y` when {lean}`x.apply post epost ⊑ y.apply post epost` for all {lean}`post` and {lean}`epost`.
Every predicate transformer is {deftech}_monotone_: if {lean}`post ⊑ post'` and {lean}`epost ⊑ epost'`, then {lean}`x.apply post epost ⊑ x.apply post' epost'`.

{docstring Lean.Order.PredTrans.apply_mono}
:::

Predicate transformers form a monad.
The {name}`pure` operator is the identity transformer; it simply instantiates the postcondition with its argument.
The {name}`bind` operator composes predicate transformers.

{docstring PredTrans.pure}

{docstring PredTrans.bind}

The helper operators {name}`PredTrans.pushArg`, {name}`PredTrans.pushExceptT`, and {name}`PredTrans.pushOptionT` modify a predicate transformer by adding a standard side effect.
They are used to implement the {name}`WP` instances for transformers such as {name}`StateT`, {name}`ExceptT`, and {name}`OptionT`; they can also be used to implement monads that can be thought of in terms of one of these.
For example, {name}`PredTrans.pushArg` is typically used for state monads, but can also be used to implement a reader monad's instance, treating the reader's value as read-only state.

{docstring PredTrans.pushArg}

{docstring PredTrans.pushExceptT}

{docstring PredTrans.pushOptionT}

### Weakest Preconditions

```lean -show
variable {Prog : Type u} {Value : Type v} [WP Prog Value Pred EPred] {prog : Prog} {post : Value → Pred} {epost : EPred}
```

The {tech}[weakest precondition] semantics of a program type is provided by the {name}`WP` type class.
An instance {lean}`WP Prog Value Pred EPred` interprets programs of type {lean}`Prog` with results of type {lean}`Value` as monotone predicate transformers over the assertion type {lean}`Pred` and the exception postcondition type {lean}`EPred`.
The type {lean}`Prog` determines {lean}`Value`, {lean}`Pred` and {lean}`EPred` as {name}`outParam`s.
The function {name}`wp` applies the interpretation: {lean}`wp prog post epost` is the weakest precondition under which the program {lean}`prog` establishes the postcondition {lean}`post` and the exception postcondition {lean}`epost`.

{docstring WP}

{docstring WP.wp}

A program {lean}`prog` that is {deftech}_conjunctive_ distributes a weakest precondition of a meet of two postconditions into a meet of the weakest preconditions of the postconditions.
The type class {name}`WP.IsConjunctive` captures this property, which allows two specifications for {lean}`prog` to be combined into a single strongest one.
This is analogous to {name}`Triple.and`, which combines {tech}[Hoare triples].

{docstring WP.IsConjunctive}

### Monads That Preserve Weakest Preconditions

::::leanSection
```lean -show
variable {m : Type u → Type v} [Monad m] {Pred EPred : Type u} [PartialOrder Pred] [PartialOrder EPred] [MonadicWP m Pred EPred] {α β : Type u} {a : α} {x : m α} {f : α → m β}
```

:::paragraph
Most of the built-in specification lemmas for {tactic}`vcgen` rely on the presence of a {name}`MonadicWP` instance.
A {name}`WP` instance is provided for a particular type, but a monad is a polymorphic type.
{lean}`StateM Nat Unit` and {lean}`StateM Nat String` are different types, but their weakest preconditions should be related.
Instances of {name}`MonadicWP` assign a {name}`WP` interpretation to every type that the monad can be applied to.
The accompanying class {name}`MonadicWP.IsLaxDistrib` states that this interpretation is a {deftech}[lax monad morphism], which means that the interpretation is _sound_ for the monad's implementations of {name Pure.pure}`pure` and {name Bind.bind}`bind`:

 * Soundness with respect to the monad's {name Pure.pure}`pure` means that, for every postcondition, the weakest precondition of {lean (type := "m α")}`pure a` is entailed by the result of applying {lean (type := "PredTrans Pred EPred α")}`PredTrans.pure a` to that postcondition, which simply asserts the postcondition for {lean}`a`.
 * Soundness with respect to the monad's {name Bind.bind}`bind` means that, for every postcondition, the weakest precondition of {lean}`x >>= f` is entailed by the result of applying {lean (type := "PredTrans Pred EPred β")}`WP.trans x >>= WP.trans ∘ f` to that postcondition, where {name Bind.bind}`>>=` is the {name PredTrans.bind}`bind` of predicate transformers.

Informally, an instance of {lean}`MonadicWP.IsLaxDistrib m` means that the weakest precondition operation distributes, up to entailment, over the monad's operations.
The distributive property is called _lax_ because it demands only entailments, rather than equivalences or equality.
Given such an instance, to prove something about a {keywordOf Lean.Parser.Term.do}`do` block it suffices to prove it about the chain of {tech (key := "do elements")}[elements] of the block.
In other words, a {name}`MonadicWP` instance together with {name}`MonadicWP.IsLaxDistrib` enables compositional reasoning about {keywordOf Lean.Parser.Term.do}`do` blocks.
:::
::::



{docstring MonadicWP}

{docstring MonadicWP.IsLaxDistrib}

::::leanSection
```lean -show
variable {m : Type u → Type v} [Monad m] {Pred EPred : Type u} [PartialOrder Pred] [PartialOrder EPred] [MonadicWP m Pred EPred] {α β : Type u} {a : α} {x : m α} {f : α → m β} {post : β → Pred} {eposts : EPred}
```
:::paragraph

Some monadic predicate transformers are {deftech}[strict monad morphisms].
This means that the interpretation is _complete_ with respect to {name Pure.pure}`pure` and {name Bind.bind}`bind`:

 * Completeness with respect to the monad's {name Pure.pure}`pure` means that, for every postcondition, the weakest precondition of {lean (type := "m α")}`pure a` is equal to the result of applying {lean (type := "PredTrans Pred EPred α")}`PredTrans.pure a` to that postcondition, which simply asserts the postcondition for {lean}`a`.
 * Completeness with respect to the monad's {name Bind.bind}`bind` means that, for every postcondition, the weakest precondition of {lean}`x >>= f` is equal to the result of applying {lean (type := "PredTrans Pred EPred β")}`WP.trans x >>= WP.trans ∘ f` to that postcondition, where {name Bind.bind}`>>=` is the {name PredTrans.bind}`bind` of predicate transformers.

An instance of {lean}`MonadicWP.IsDistrib m` means that the weakest precondition operation distributes over the monad's operations without loss of logical strength.
In particular, rewriting {lean}`wp (x >>= f) post eposts` into {lean}`wp x (fun a => wp (f a) post eposts) eposts` results in a goal that's provable exactly when the original goal was provable.
These instances enable the lemmas {name Std.WP.MonadicWP.wp_pure_eq}`MonadicWP.wp_pure_eq` and {name Std.WP.MonadicWP.wp_bind_eq}`MonadicWP.wp_bind_eq` to be used with {tactic}`rw` and {tactic}`simp` to rewrite goals that use predicate transformers.
:::
::::


{docstring MonadicWP.IsDistrib}

:::example "Missing `MonadicWP` Instance"
```imports -show
import Std.WP
import Std.Tactic.Do
```
```lean -show
open Std.WP Lean.Order

set_option experimental.vcgen true

```

The single-field structure {name}`Identity` acts like the identity monad {name}`Id`. It has a {name}`WP` instance, but no {name}`MonadicWP` instance:
```lean
structure Identity (α : Type u) where
  run : α

variable {α : Type u}

instance : Monad Identity where
  pure x := ⟨x⟩
  bind x f := f x.run

instance : WP (Identity α) α Prop EStack⟨⟩ where
  trans x := PredTrans.mk
    (apply := fun post _ => post x.run)
    (apply_mono := fun hpost _ => hpost x.run)

theorem Identity.of_run_eq_wp {x : α} {prog : Identity α}
    (h : Identity.run prog = x) (P : α → Prop)
    (hwp : wp prog P ()) : P x := by
  simp_all [wp, WP.trans, ← h]
```

```lean -show
instance : LawfulMonad Identity :=
  LawfulMonad.mk' Identity
    (id_map := fun _ => rfl)
    (pure_bind := fun _ _ => rfl)
    (bind_assoc := fun _ _ _ => rfl)
```

The missing instance prevents {tactic}`vcgen` from using its specifications for {name}`pure` and {name}`bind`.
For example, the following function reverses a list with a {keywordOf Lean.Parser.Term.doFor}`for` loop in {name}`Identity`:
```lean
def rev (xs : List α) : Identity (List α) := do
  let mut out := []
  for x in xs do
    out := x :: out
  return out
```
The theorem {name}`rev_correct` states that {name}`rev` agrees with {name}`List.reverse`.
Without a {name}`MonadicWP` instance, {tactic}`vcgen` cannot decompose {name}`rev` into a sequence of steps in {name}`Id` and reports that no specification applies to the program:
```lean +error -keep (name := noInst)
theorem rev_correct {xs : List α} :
    (rev xs).run = xs.reverse := by
  generalize h : (rev xs).run = x
  apply Identity.of_run_eq_wp h
  vcgen [rev]
```
```leanOutput noInst
No spec applicable to program do
  let __s ←
    forIn xs out fun x __s =>
        have out := __s;
        have out := x :: out;
        pure (ForInStep.yield out)
  have out : List α := __s
  pure out in monad Identity. Candidates were [SpecProof.global Std.WP.Spec.bind].
```
When no specification is applicable to {name}`bind`, the problem is usually a missing {name}`MonadicWP` instance.
The issue can be resolved by adding a suitable instance:
```lean
instance : MonadicWP Identity Prop EStack⟨⟩ where
  toWP _ := inferInstance

instance : MonadicWP.IsLaxDistrib Identity where
  pure_le _ := fun _ _ => by simp [WP.trans, pure]
  bind_le _ _ := fun _ _ => by simp [WP.trans, bind]
```
With this instance, and a suitable invariant, {tactic}`vcgen` and the {tactic}`grind`-mode {ref "grind-interactive"}[tactic] {grindTactic}`finish` can prove the theorem.
```lean
theorem rev_correct {xs : List α} :
    (rev xs).run = xs.reverse := by
  generalize h : (rev xs).run = x
  apply Identity.of_run_eq_wp h
  simp only [rev]
  vcgen invariants
  · fun pref suff out => out = pref.reverse
  with finish
```
:::

### Soundness Lemmas
%%%
tag := "vcgen-soundness"
%%%

Monads that can be invoked from pure code typically provide an invocation operator that takes any required input state as a parameter and returns either a value paired with an output state or some kind of exceptional value.
Examples include {name}`StateT.run`, {name}`ExceptT.run`, and {name}`Id.run`.
{deftech}_Soundness lemmas_ provide a bridge between statements about invocations of monadic programs and those programs' {tech}[weakest precondition] semantics as given by their {name}`WP` instances.
They show that a property about the invocation is true if its weakest precondition is true.

{docstring Id.of_run_eq_wp}

{docstring StateM.of_run_eq_wp}

{docstring StateM.of_run'_eq_wp}

{docstring ReaderM.of_run_eq_wp}

{docstring Except.of_eq_wp}

{docstring Option.of_eq_wp}

{docstring EStateM.of_run_eq_wp}

## Hoare Triples

A {deftech}_Hoare triple_{citep hoare69}[] consists of a precondition, a program, and a postcondition.
Running the program in a state for which the precondition is true results in a state where the postcondition is true.

{docstring Triple}

::::syntax term (title := "Hoare Triples")
```grammar
⦃ $_ ⦄ $_ ⦃ $_ ⦄
```
```grammar
⦃ $_ ⦄ $_ ⦃ $_; $_ ⦄
```
:::leanSection
```lean -show
universe z
variable {Prog : Type u} {Value : Type v} {Pred : Type w} {EPred : Type z} [PartialOrder Pred] [CompleteLattice EPred] [WP Prog Value Pred EPred] {x : Prog} {P : Pred} {Q : Value → Pred} {E : EPred}
```
{lean}`⦃ P ⦄ x ⦃ Q; E ⦄` is syntactic sugar for {lean}`Triple x P Q E`.
When the exception postcondition is omitted, as in {lean}`⦃ P ⦄ x ⦃ Q ⦄`, it defaults to the bottom assertion {lean (type := "EPred")}`⊥`, asserting that the program does not throw an exception.
:::
::::

{docstring Triple.and}

{docstring Triple.mp}

## Specification Lemmas

{deftech}_Specification lemmas_ are designated theorems that associate a Hoare triple with a program construct, such as {name Bind.bind}`bind`, {name Pure.pure}`pure`, a loop, or an application of a library function.
A given program construct may have multiple specification lemmas that are applicable in different situations; they are tried in priority order until one can be instantiated.
:::leanSection
```lean -show
variable {prog : Prog} {P : Pred} {Q : Value → Pred} {E : EPred}
variable {A : Sort u} {B : A → Sort v} {f : (a : A) → B a}
```
The {tactic}`vcgen` tactic decomposes a goal {lean}`P ⊑ wp prog Q E` by applying a specification lemma whose program matches {lean}`prog`, as the section on {ref "vcgen-verification-conditions"}[verification conditions] describes.
If no specification lemma applies to {lean}`prog`, then {tactic}`vcgen` reports an error that names {lean}`prog` and the candidate lemmas.
Specification lemmas make reasoning about programs _modular_: the specification lemma of a function {lean}`f` is proved once, and {tactic}`vcgen` applies it at every call of {lean}`f` without unfolding the definition of {lean}`f`.
In this respect, {name Pure.pure}`pure` and {name Bind.bind}`bind` are ordinary functions: the specification lemmas {name}`Spec.pure` and {name}`Spec.bind` hold in every monad with a {name}`MonadicWP` instance.
:::

When applied to a theorem whose statement is a Hoare triple, the {attr}`spec` attribute registers the theorem as a specification lemma.
These lemmas are used in order of priority.

The {attr}`spec` attribute may also be applied to definitions.
On definitions, it indicates that the definition should be unfolded during verification condition generation.

:::syntax attr (title := "Specification Lemmas")
```grammar
spec $[$_:prio]?
```
{includeDocstring Lean.Parser.Attr.spec}
:::

A {deftech}_logical variable_ is a universally quantified variable of a specification lemma that does not occur in the program.
Logical variables are used to relate the initial state to the final state and the return value.

An {deftech}_auto-framing specification_ is a specification lemma whose postcondition is a universally quantified variable, with a precondition that is stated in terms of that variable.
When {tactic}`vcgen` applies an auto-framing specification, unification instantiates the postcondition with the assertion that the rest of the program requires; this means that there's no need to prove that the postcondition {tech (key := "entails")}[entails] the subsequent precondition.
Every fact that the postcondition states about parts of the state that the program does not change is preserved without further proof.
As an example, the specification lemma {name}`Spec.bind` is auto-framing: its precondition is the weakest precondition of the first action with respect to the weakest precondition of the second.

```signature
Std.WP.Spec.bind.{u, v, w, w'}
  {m : Type u → Type v}
  {Pred : Type w} {EPosts : Type w'}
  [Lean.Order.PartialOrder Pred] [Lean.Order.PartialOrder EPosts]
  [MonadicWP m Pred EPosts]
  {α β : Type u} {post : β → Pred} {eposts : EPosts}
  [Monad m] [MonadicWP.IsLaxDistrib m]
  (x : m α) (f : α → m β) :
  ⦃ wp x
      (fun a =>
        binderNameHint a f
          (wp (f a) post
            eposts))
      eposts ⦄
  x >>= f
  ⦃ post; eposts ⦄
```

:::example "Logical Variables"
```imports -show
import Std.WP
import Std.Tactic.Do
```
```lean -show
open Std.WP Lean.Order

set_option experimental.vcgen true

```

The function {name}`double` doubles the value of a {name}`Nat` state:
```lean
def double : StateM Nat Unit := do
  modify (2 * ·)
```
Its specification should _relate_ the initial and final states, but it cannot know their precise values.
The specification uses a logical variable to stand for the initial state:
```lean
theorem double_spec {n : Nat} :
    ⦃ fun s => s = n ⦄ double ⦃ fun _ s => s = 2 * n ⦄ := by
  simp [double]
  vcgen with finish
```

The assertion in the precondition is a function because the assertion type of {lean}`StateM Nat` is {lean}`Nat → Prop`.

:::
```lean -show -keep
-- Test preceding examples' claims
#synth WP (StateM Nat Unit) Unit (Nat → Prop) EStack⟨⟩
```

## Invariant Specifications

The {tech}[specification lemmas] for {name}`ForIn.forIn` and {name}`ForIn'.forIn'` take parameters of type {name}`Invariant`, and {tactic}`vcgen` ensures that invariants are not accidentally generated by other automation.

{docstring Invariant}

Invariants use lists to model the sequence of values in a {keywordOf Lean.Parser.Term.doFor}`for` loop.
An invariant is a function of the prefix of elements that the loop has already consumed, the suffix of elements that remain, the current accumulator state, and any further state arguments of the monad's assertion language.


:::leanSection
```lean -show
variable {γ β : Type} {x : γ}
```
When a loop contains a {keywordOf Lean.Parser.Term.doReturn}`return`, the loop's state type includes an additional {name}`Option` value that tracks whether an early return occurred, and if so, the returned value.
In other words, the state type has the form {lean}`Option γ × β`.
The first projection is {name Option.none}`none` when no early return has occurred, and {lean}`some x` when {lean}`x` is returned early.

The {tech}[specification lemma] {name Std.WP.Spec.forIn_pure_earlyReturn}`Spec.forIn_pure_earlyReturn` applies to loops that return early.
It provides an interface for reasoning about early return directly, rather than via the encoding.
In addition to {name}`Spec.forIn_pure_earlyReturn`, there are similar special-purpose lemmas for other structures that support loops.


:::

{docstring Spec.forIn_pure_earlyReturn}

{docstring Spec.forIn'_pure_earlyReturn}

{docstring Spec.forIn_string_earlyReturn}

{docstring Spec.forIn_stringSlice_earlyReturn}

{docstring Spec.forIn_loop_earlyReturn}

:::paragraph
These lemmas transform invariants for loops without early return into invariants for loops with early return.
Given an invariant for the loop's mutable variables, the lemmas construct a suitable invariant that includes the value that might be returned early.
They require a specification of how the loop body preserves the invariant in `step`:

 * The {name ForInStep.yield}`yield` case shows that continuing ordinarily to the next iteration preserves the invariant, after updating its view of the collection.
 * The {name ForInStep.done}`done` cases track uses of {keywordOf Lean.Parser.Term.doBreak}`break` (with {name Option.none}`none`) and {keywordOf Lean.Parser.Term.doReturn}`return` (with {name Option.some}`some`).
 * The {name ForInStep.yield}`yield` case with {name Option.some}`some` must be impossible, because a loop that has returned early does not continue with another iteration.

The `exit` premise must demonstrate that the final invariant suffices for the code after the loop to establish the postcondition.
These lemmas are found automatically by {tactic}`vcgen`.
However, understanding their structure can make it much easier to understand why a loop has the verification conditions that it does.
:::


:::example "Invariants for Loops with Early Return"
```imports -show
import Std.WP
import Std.Tactic.Do
```
```lean -show
open Std.WP Lean.Order

set_option experimental.vcgen true
```

This function contains a loop that terminates as soon as it sees a negative number, returning it:
```lean
def findNeg (xs : List Int) : Option Int := Id.run do
  for x in xs do
    if x < 0 then
      return some x
  return none
```
One potential specification for this loop is that if it returns {name Option.some}`some`, then the returned value is a negative member of the list, while if it returns {name Option.none}`none`, then there are no negative values in the list.
After using {tactic}`vcgen`, there are a number of unfinished goals:
```lean (name := findNegGoals) +error
theorem findNeg_goals (xs : List Int) :
    (∀ y, findNeg xs = some y → y ∈ xs ∧ y < 0) ∧
    (findNeg xs = none → ∀ y ∈ xs, 0 ≤ y) := by
  generalize h : findNeg xs = r
  apply Id.of_run_eq_wp h
  clear h r
  vcgen
```

The first unfinished goal is an invariant for the loop.
Because {tactic}`vcgen` used the specification lemma {name}`Spec.forIn_pure_earlyReturn`, the invariant doesn't need to track early returns itself.
This reasoning is captured in subsequent verification conditions.
The value of the invariant provided in this case appears as the metavariable ?inv1 in subsequent goals.
```leanOutputGoal findNegGoals (goal := "inv1")
case inv1
xs : List Int
⊢ Invariant Int PUnit Prop
```

The first verification condition is that the invariant holds at the start of the loop:
```leanOutputGoal findNegGoals (goal := "vc1")
case vc1
xs : List Int
⊢ ?inv1 [] (ForIn.toList xs) PUnit.unit
```
The next three verification conditions come from the {name ForInStep.done}`done` and {name Option.some}`some` case of the `step` premise of {name}`Spec.forIn_pure_earlyReturn`.
They describe the early return from the loop.
Due to simplification, there is one verification condition for each conjunct in the {name Option.some}`some` case of the theorem statement:
```leanOutputGoal findNegGoals (goal := "vc2")
case vc2
xs pref✝ : List Int
cur✝ : Int
suff✝ : List Int
_h✝ : ForIn.toList xs = pref✝ ++ cur✝ :: suff✝
b✝ : PUnit
a✝ : ?inv1 pref✝ (cur✝ :: suff✝) b✝
h✝ : cur✝ < 0
x✝¹ : Int
x✝ : some cur✝ = some x✝¹
⊢ x✝¹ ∈ xs
```
```leanOutputGoal findNegGoals (goal := "vc3")
case vc3
xs pref✝ : List Int
cur✝ : Int
suff✝ : List Int
_h✝ : ForIn.toList xs = pref✝ ++ cur✝ :: suff✝
b✝ : PUnit
a✝ : ?inv1 pref✝ (cur✝ :: suff✝) b✝
h✝ : cur✝ < 0
x✝¹ : Int
x✝ : some cur✝ = some x✝¹
⊢ x✝¹ < 0
```
The next goal is the {name Option.none}`none` conjunct of the specification, which is on the early-return path.
Because early return always returns {name Option.some}`some`, there is an inconsistent assumption in the context, which renders this goal easy to prove:
```leanOutputGoal findNegGoals (goal := "vc4")
case vc4
xs pref✝ : List Int
cur✝ : Int
suff✝ : List Int
_h✝ : ForIn.toList xs = pref✝ ++ cur✝ :: suff✝
b✝ : PUnit
a✝ : ?inv1 pref✝ (cur✝ :: suff✝) b✝
h✝ : cur✝ < 0
x✝² : some cur✝ = none
x✝¹ : Int
x✝ : x✝¹ ∈ xs
⊢ 0 ≤ x✝¹
```

The next goal comes from the {name ForInStep.yield}`yield` and {name Option.none}`none` case of `step`.
It requires that the invariant be preserved by a loop iteration that does not return early.
This goal provides some insight into what the invariant should be.
Assuming that the prefix satisfies the invariant and that the current element is nonnegative, it should be possible to demonstrate that the extended prefix also satisfies the invariant:
```leanOutputGoal findNegGoals (goal := "vc5")
case vc5
xs pref✝ : List Int
cur✝ : Int
suff✝ : List Int
_h✝ : ForIn.toList xs = pref✝ ++ cur✝ :: suff✝
b✝ : PUnit
a✝ : ?inv1 pref✝ (cur✝ :: suff✝) b✝
h✝ : ¬cur✝ < 0
⊢ ?inv1 (pref✝ ++ [cur✝]) suff✝ PUnit.unit
```

The next two goals are trivial cases that arise from the loop running to completion.
They come from the `exit` premise of {name}`Spec.forIn_pure_earlyReturn`.
When the loop terminates normally, {name}`findNeg` returns {name Option.none}`none`, so the cases for {name Option.some}`some` have inconsistent assumptions:
```leanOutputGoal findNegGoals (goal := "vc6")
case vc6
xs : List Int
b✝ : PUnit
a✝ : ?inv1 (ForIn.toList xs) [] b✝
x✝¹ : Int
x✝ : none = some x✝¹
⊢ x✝¹ ∈ xs
```
```leanOutputGoal findNegGoals (goal := "vc7")
case vc7
xs : List Int
b✝ : PUnit
a✝ : ?inv1 (ForIn.toList xs) [] b✝
x✝¹ : Int
x✝ : none = some x✝¹
⊢ x✝¹ < 0
```

Finally, upon termination, the invariant should guarantee the function's postcondition when the entire list is taken as the prefix.
This verification condition also comes from the `exit` premise of {name}`Spec.forIn_pure_earlyReturn`.
Examining the goal reveals that the invariant needs to imply that all elements of the list are nonnegative:
```leanOutputGoal findNegGoals (goal := "vc8")
case vc8
xs : List Int
b✝ : PUnit
a✝ : ?inv1 (ForIn.toList xs) [] b✝
x✝¹ : Int
x✝ : x✝¹ ∈ xs
⊢ 0 ≤ x✝¹
```

Providing a suitable invariant allows {grindTactic}`finish` to dispatch all the verification conditions.
A good choice is that every element of the prefix is nonnegative:
```lean
theorem findNeg_spec (xs : List Int) :
    (∀ y, findNeg xs = some y → y ∈ xs ∧ y < 0) ∧
    (findNeg xs = none → ∀ y ∈ xs, 0 ≤ y) := by
  generalize h : findNeg xs = r
  apply Id.of_run_eq_wp h
  vcgen invariants
  · fun pref suff _ => ∀ y ∈ pref, 0 ≤ y
  with finish
```
:::


# Verification Conditions
%%%
tag := "vcgen-verification-conditions"
%%%

The {tactic}`vcgen` tactic converts a goal that's expressed in terms of weakest preconditions to a set of invariants and verification conditions that, together, suffice to prove the original goal.
In particular, {tech}[Hoare triples] are defined in terms of weakest preconditions, so {tactic}`vcgen` can be used to prove them.

:::leanSection
```lean -show
variable {m : Type u → Type v} [Monad m] {Pred EPred : Type u} [CompleteLattice Pred] [CompleteLattice EPred] [MonadicWP m Pred EPred] [MonadicWP.IsLaxDistrib m] {α β : Type u} {e e' : m α} {P P' R : Pred} {Q Q' : α → Pred} {E E' : EPred} {φ : Prop} {x : m β} {f : β → m α} {a : β} {γ : Sort w} {e₁ e₂ : γ}
```
{TODO}[This model does not cover frames: the `frames` clause and frameprocs.]
The verification conditions for a goal are generated using the same machinery as {tactic}`grind`.
Generation proceeds as follows:
1. The goal is brought into the form of an {tech (key := "entails")}[entailment] {lean}`P ⊑ R` between assertions.
   Binders are introduced, {tech}[Hoare triples] are unfolded to {lean}`P ⊑ wp e Q E`, and goals of the form {lean}`wp e Q E` become {lean}`⊤ ⊑ wp e Q E`.
2. The precondition {lean}`P` is moved into the local context: a pure assertion {lean (type := "Pred")}`⌜φ⌝` becomes a hypothesis {lean}`φ`, an {ref "vcgen-assertion-lattices"}[existential] {name Lean.Order.iSup}`⨆` becomes a variable, and the arguments of a state predicate become variables.
3. The assertion {lean}`R` is recursively decomposed into goals based on its connectives: meets {name Lean.Order.meet}`⊓` are split into one goal per conjunct, the antecedents of {name Lean.Order.himp}`⇨` are moved into the precondition, pure assertions {lean (type := "Pred")}`⌜φ⌝` are transformed into the proposition {lean}`φ`, and {name Lean.Order.top}`⊤` goals are closed immediately.
4. If {lean}`R` is {lean}`wp e Q E`, then the program {lean}`e` is decomposed:
   1. A {keywordOf Lean.Parser.Term.«let»}`let`-binding is introduced, becoming a hypothesis.
   2. An application of an {tech}[auxiliary matching function] whose {tech (key := "match discriminant")}[discriminant] is a constructor application is reduced; any other conditional or match is split into one goal per branch.
   3. An application of a function is handled by the first applicable specification lemma in priority order.
      Hypotheses that are Hoare triples also count as specification lemmas.
      Lean includes specification lemmas for {name Bind.bind}`bind`, {name Pure.pure}`pure`, {name}`ForIn.forIn` and the other functions that result from desugaring {keywordOf Lean.Parser.Term.do}`do`-notation.
      If no specification lemma applies, then {tactic}`vcgen` reports an error.

      A specification lemma {lean}`P' ⊑ wp e' Q' E'` is applied by transitivity of {name Lean.Order.PartialOrder.rel}`⊑`: the goal {lean}`P ⊑ wp e Q E` follows from {lean}`P ⊑ P'` and {lean}`wp e' Q' E' ⊑ wp e Q E`.
      The second entailment holds when {lean}`e'` unifies with {lean}`e`, {lean}`Q' ⊑ Q` and {lean}`E' ⊑ E`.
      In effect, {tactic}`vcgen` replaces the weakest precondition in the goal by the precondition of the lemma, which gives the new goal {lean}`P ⊑ P'`.
   5. The variables in the lemma that occur in the program are instantiated using unification.
      The universally quantified postcondition of an {tech}[auto-framing specification] becomes {lean}`Q`, so {lean}`Q' ⊑ Q` holds by reflexivity and no goal for the postcondition remains.
      Otherwise, the entailments {lean}`Q' ⊑ Q` and {lean}`E' ⊑ E` become new goals.
      Assumptions of a type registered with {attr}`spec_invariant_type` become invariant goals.
      The {tech}[logical variables] of the lemma appear as metavariables in all of these new goals.
5. Each new goal is processed again from step 1.
   For example, the specification lemma {name}`Spec.bind` is auto-framing and has the precondition {lean}`wp x (fun a => wp (f a) Q E) E`.
   For a goal {lean}`P ⊑ wp (x >>= f) Q E`, the new goal is {lean}`P ⊑ wp x (fun a => wp (f a) Q E) E`.
   When a specification lemma for {lean}`x` applies to this goal, the entailment between the postconditions has {lean}`wp (f a) Q E` on the right, so the rest of the program is decomposed in the same way.
   Before a new goal is processed, its hypotheses are {tech (key := "internalization")}[internalized] into {tactic}`grind`'s “whiteboard”, and a goal whose hypotheses are contradictory is dropped.
6. The verification conditions are the remaining goals that cannot be further decomposed by these steps.
   Before each verification condition is emitted, {tactic}`vcgen` solves its conjuncts that are either {lean}`True` or an equality {lean (type := "Prop")}`e₁ = e₂` where {lean}`e₁` and {lean}`e₂` can be made definitionally equal by unification.
   Solving an equality can assign a metavariable, so some logical variables become assigned: a conjunct `s = ?n` assigns `?n := s`.
   The unsolved conjuncts remain as the verification condition.
7. The resulting subgoals receive the names `inv1`, `inv2`, … for invariants and `vc1`, `vc2`, … for verification conditions, in the order of generation.

VC generation stops early after {name Lean.Elab.Tactic.Do.VCGen.Config.stepLimit}`stepLimit` program steps.
An {keywordOf Lean.Parser.Tactic.vcgen}`until` clause stops VC generation at the first program that matches the given pattern.
A {keywordOf Lean.Parser.Tactic.vcgen}`with` clause runs the given {tactic}`grind`-mode step on every remaining verification condition.
During generation, verification conditions are simplified with the theorems in the {attr}`vcgen_simp` simp set and by evaluating ground arithmetic expressions and checking decidable equalities.
The clause {keywordOf Lean.Parser.Tactic.vcgen}`simp` `[h₁, h₂]` adds `h₁` and `h₂` as further rewrite rules, and setting {name Lean.Elab.Tactic.Do.VCGen.Config.simp}`simp` to {lean}`false` disables the rewriting altogether.
This keeps the intermediate goals in a normal form that the user chooses: for example, a sequence of state updates can fold into one constructor application, so that the goals do not grow with the number of updates.
Simplified hypotheses also help {tactic}`grind` to detect contradictory goals.
:::

# Enabling {tactic}`vcgen` For Monads

If a monad is implemented in terms of {tech}[monad transformers] that are provided by the Lean standard library, such as {name}`ExceptT` and {name}`StateT`, then it should not require additional instances to work with {tactic}`vcgen`.
Other monads will require instances of {name}`WP`, {name}`LawfulMonad`, and {name}`MonadicWP`.

Once the basic instances are provided, the next step is to prove a {ref "vcgen-soundness"}[soundness lemma].
This lemma should show that the weakest precondition for running the monadic computation and asserting a desired predicate is in fact sufficient to prove the predicate.

In addition to the definition of the monad, typical libraries provide a set of primitive operators.
Each of these should be provided with a {tech}[specification lemma].
It may additionally be useful to make the internals of the state private, and export a carefully-designed set of assertion operators.

The specification lemmas for the library's primitive operators should preserve every fact about the state that they do not deliberately hide.
While it's often easier to think in terms of how the operator transforms an input state into an output state, {tech}[verification condition] generation works more reliably when the postcondition is universally quantified, so that automation can instantiate it with the precondition of the next statement instead of proving an entailment.

:::example "Auto-Framing Specifications"
```imports -show
import Std.WP
import Std.Tactic.Do
```
```lean -show
open Std.WP Lean.Order

set_option experimental.vcgen true

```

The function {name}`double` doubles a natural number state:
```lean
def double : StateM Nat Unit := do
  modify (2 * ·)
```
Thinking chronologically, a reasonable specification is that the value of the output state is twice that of the input state.
This is expressed using a {tech}[logical variable] that stands for the initial state:
```lean -keep
theorem double_spec {n : Nat} :
    ⦃ fun s => s = n ⦄ double ⦃ fun _ s => s = 2 * n ⦄ := by
  simp [double]
  vcgen with finish
```
However, an equivalent {tech}[auto-framing specification] leads to smaller verification conditions when {name}`double` is used in other functions:
```lean
@[spec]
theorem better_double_spec {Q : Unit → Nat → Prop} :
    ⦃ fun s => Q () (2 * s) ⦄ double ⦃ Q ⦄ := by
  simp [double]
  vcgen with finish
```
```lean -show
variable {Q : Unit → Nat → Prop}
```
Now, the precondition merely states that the postcondition should hold for double the initial state.
Any property that {lean}`Q` states about state that {name}`double` does not change, such as a second state layer in a monad transformer stack, holds after the call.
At a call of {name}`double`, {tactic}`vcgen` instantiates {lean}`Q` with the postcondition that the rest of the program requires, so no entailment between postconditions remains as a verification condition.

The precondition of {name}`better_double_spec` is exactly the weakest precondition of {name}`double`, so callers depend on the complete behavior of {name}`double`.
An auto-framing specification can also leave details open.
For example, the precondition {lean (type := "Nat → Prop")}`fun s => ∀ s', s ≤ s' → Q () s'` only promises that {name}`double` does not decrease the state.
:::

:::example "A Logging Monad"
```imports -show
import Std.WP
import Std.Tactic.Do
```
```lean -show
open Std.WP Lean.Order

set_option experimental.vcgen true

```

The monad {name}`LogM` maintains an append-only log during a computation:
```lean
structure LogM (β : Type u) (α : Type v) : Type (max u v) where
  log : Array β
  value : α

instance : Monad (LogM β) where
  pure x := ⟨#[], x⟩
  bind x f :=
    let { log, value } := f x.value
    { log := x.log ++ log, value }
```
It has a {name}`LawfulMonad` instance as well.
```lean -show
instance : LawfulMonad (LogM β) where
  map_const := rfl
  id_map x := rfl
  seqLeft_eq x y := rfl
  seqRight_eq x y := rfl
  pure_seq g x := by
    simp [pure, Seq.seq, Functor.map]
  bind_pure_comp f x := by
    simp [pure, bind, Functor.map]
  bind_map f x := by
    simp [bind, Seq.seq, Functor.map]
  pure_bind x f := by
    simp [pure, bind]
  bind_assoc x f g := by
    simp [bind]
```

The log can be written to using {name}`log`, and a value and the associated log can be computed using {name}`LogM.run`.
```lean
def log (v : β) : LogM β Unit := { log := #[v], value := () }

def LogM.run (x : LogM β α) : α × Array β := (x.value, x.log)
```

Rather than writing it from scratch, the {name}`WP` instance uses {name}`PredTrans.pushArg`.
This operator was designed to model state monads, but {name}`LogM` can be seen as a state monad that can only append to the state.
This appending is visible in the body of the instance, where the initial state and the log that resulted from the action are appended:
```lean
instance : WP (LogM β α) α (Array β → Prop) EStack⟨⟩ where
  trans
    | { log, value } =>
      PredTrans.pushArg (fun s => pure (value, s ++ log))
```

The {name}`MonadicWP` instance also benefits from the conceptual model as a state monad and admits very short proofs:
```lean
instance : MonadicWP (LogM β) (Array β → Prop) EStack⟨⟩ where
  toWP _ := inferInstance

instance : MonadicWP.IsLaxDistrib (LogM β) where
  pure_le x := fun post epost => by
    simp [Lean.Order.le_pi_eq_forall, WP.trans, pure]
  bind_le x f := fun post epost => by
    simp [Lean.Order.le_pi_eq_forall, WP.trans, bind]
```

The soundness lemma has one important detail: the weakest precondition is applied to the empty array.
This is necessary because the logging computation has been modeled as an append-only state, so there must be some initial state.
Semantically, the empty array is the correct choice so as to not place items in a log that don't come from the program; technically, it must also be a value that commutes with the append operator on arrays.
```lean
theorem LogM.of_run_eq_wp {α : Type u} {β : Type v}
    {x : α × Array β} {prog : LogM β α}
    (h : LogM.run prog = x) (P : α × Array β → Prop)
    (hwp : wp prog (fun v l => P (v, l)) () #[]) : P x := by
  rw [← h]
  simp [wp, WP.trans] at hwp
  exact hwp
```

Next, each operator in the library should be provided with a specification lemma.
There is only one: {name}`log`.
For new monads, these proofs must often break the abstraction boundaries of {tech}[Hoare triples] and weakest preconditions; the specifications that they provide can then be used abstractly by clients of the library.
```lean
theorem log_spec {x : β} {s' : Array β} :
    ⦃ fun s => s = s' ⦄ log x ⦃ fun _ s => s = s'.push x ⦄ := by
  constructor
  simp [log, wp, WP.trans, Lean.Order.le_pi_eq_forall]
```

A better specification for {name}`log` is an {tech}[auto-framing specification]:
```lean
@[spec]
theorem log_spec_better {x : β} {Q : Unit → Array β → Prop} :
    ⦃ fun s => Q () (s.push x) ⦄ log x ⦃ Q ⦄ := by
  constructor
  simp [log, wp, WP.trans, Lean.Order.le_pi_eq_forall]
```

A function {name}`logUntil` that logs all the natural numbers up to some bound will always result in a log whose length is equal to its argument:
```lean
def logUntil (n : Nat) : LogM Nat Unit := do
  for i in 0...n do
    log i

theorem logUntil_length {n : Nat} : (logUntil n).run.2.size = n := by
  generalize h : (logUntil n).run = x
  unfold logUntil at h
  apply LogM.of_run_eq_wp h
  vcgen invariants
  · fun pref suff _ s => pref.length = s.size
  all_goals simp_all [Std.Internal.ForIn.toList_rco]
```
:::

# Discharging Verification Conditions
%%%
tag := "vcgen-discharging"
%%%

The verification conditions that {tactic}`vcgen` produces are ordinary Lean goals, so any tactic can discharge them.
However, because {tactic}`vcgen` uses {tactic}`grind`'s internal representations, it is often fastest to discharge them using {ref "grind-interactive"}[`grind` tactics].
The {keywordOf Lean.Parser.Tactic.vcgen}`with` clause runs a single {tactic}`grind`-mode step, typically {grindTactic}`finish`, on every remaining verification condition.
The step runs inside the goal context that {tactic}`vcgen` {tech (key:="internalization")}[internalized] into {tactic}`grind`'s “whiteboard” during generation, so the context is not re-internalized for every verification condition.
Internalizing the context of a single verification condition takes time linear in the size of that context, so internalizing the context prefix that all verification conditions share only once is cheaper than internalizing each context on its own.
If {grindTactic}`finish` succeeds at closing only some of the goals, wrapping it in {grindTactic}`try` suppresses the errors.

When working with concrete monads, the verification conditions speak directly about result values and states.
Monad-polymorphic theorems instead lead to goals over an {ref "vcgen-assertion-lattices"}[abstract assertion lattice].
{tactic}`grind` discharges such goals when they reduce to entailments between pure assertions, as in the following example. Other goals over an abstract lattice can require a manual proof.

:::example "Monad-Polymorphic Proofs" (tag := "vcgen-monad-polymorphic")
```imports -show
import Std.WP
import Std.Tactic.Do
```
```lean -show
open Std.WP Lean.Order

set_option experimental.vcgen true

```
The function {name}`bump` increments its state by the indicated amount and returns the resulting value.
The underlying monad {lean}`m` and its assertion types stay abstract.
Because the assertion type {lean}`Pred` is abstract, the specification below embeds its propositions with {tech}[corner brackets].
```lean
variable {m : Type → Type v} [Monad m]
variable {Pred EPred : Type}
variable [CompleteLattice Pred] [CompleteLattice EPred]
variable [MonadicWP m Pred EPred] [MonadicWP.IsLaxDistrib m]

def bump (n : Nat) : StateT Nat m Nat := do
  modifyThe Nat (· + n)
  getThe Nat
```

The specification lemma for {name}`bump` quantifies over the abstract assertion lattice, and its verification conditions are entailments in that lattice.
The {grindTactic}`finish` step discharges them:
```lean
theorem bump_correct :
    ⦃ fun n => ⌜n = k⌝ ⦄
    bump (m := m) i
    ⦃ fun r n => ⌜r = n ∧ n = k + i⌝ ⦄ := by
  vcgen [bump] with finish
```
:::
