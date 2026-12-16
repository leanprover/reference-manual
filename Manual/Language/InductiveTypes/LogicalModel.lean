/-
Copyright (c) 2024 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

import VersoManual
import Manual.Meta
import Manual.Papers

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

open Lean.Parser.Command («inductive» «structure» declValEqns computedField)

set_option maxRecDepth 800

#doc (Manual) "Logical Model" =>
%%%
tag := "inductive-types-logical-model"
%%%

# Impredicativity
%%%
tag := "inductive-is-impredicative"
%%%

```lean -show
open Lean Elab Command
def checkImpred (t : Name) (expected? : Option Bool := none) : CommandElabM Unit := do
  let some ci := (← getEnv).find? t
    | logError m!"not found"; return
  match ci with
  | .inductInfo i =>
    if let some expected := expected? then
      if i.isImpredicative == expected then return
      else logError m!"`{.ofConstName t}` is {if expected then m!"not " else m!""}impredicative"
    else
      logInfo <| m!"`{.ofConstName t}` is {if i.isImpredicative then m!"" else m!"not "}impredicative"
  | _ => logError m!"not inductive"; return
```

An inductive type is {deftech (key := "impredicative inductive")}_impredicative_ if its resulting universe is {lean}`Prop` for every assignment of its universe variables and there exists an assignment of its universe variables in which a constructor has a field that is not a proof.
Inductive predicates or propositions are also impredicative when there is a nested occurrence of an impredicative inductive type.
If any inductive type in a mutual block is impredicative, then all of them are.

:::example "Impredicative Inductive Types"
Conjunction is not impredicative because there is no assignment of its nonexistent universe variables that results in a non-proof constructor field.
```lean
inductive Conj (P Q : Prop) : Prop where
  | intro (p : P) (q : Q) : Conj P Q
```
```lean  -show -keep
#eval checkImpred ``Conj false
```

The highly polymorphic type {name}`Box` is not impredicative because assigning universe level 1 to `u` results in a {lean}`Type` rather than a {lean}`Prop`.
To be impredicative, all assignments must result in a proposition:
```lean
inductive Box (α : Sort u) : Sort u where
  | mk (x : α) : Box α
```
```lean  -show -keep
#eval checkImpred ``Box false
```

This version of existential quantification is impredicative:
```lean
inductive Ex {α : Sort u} (p : α → Prop) : Prop where
  | intro (x : α) : p x → Ex p
```
```lean  -show -keep
#eval checkImpred ``Ex true
```
```lean -show
variable {α : Sort u} (x : α)
```
This is because the type of the field {lean}`x` on the constructor {name}`Ex.intro` is not a {lean}`Prop` when `u` is assigned any level other than 0.

Propositional equality is not impredicative.
It is a {lean}`Prop`, and any assignment of a non-zero level to `u` results in {lean}`α` not being a proposition.
However, the constructor {name}`Equal.rfl` has no fields, because both {lean}`α` and {lean}`x` are {tech}[parameters] of the type.
```lean
inductive Equal (α : Sort u) (x : α) : α → Prop where
  | rfl : Equal α x x
```
```lean  -show -keep
#eval checkImpred ``Equal false
```

Predicates with multiple constructors may be impredicative.
{name}`EitherEx` is impredicative because both constructors have a non-proof field:
```lean
inductive EitherEx {α : Sort u} (p p' : α → Prop) : Prop where
  | inl (x : α) : p x → EitherEx p p'
  | inr (x : α) : p' x → EitherEx p p'
```
```lean  -show -keep
#eval checkImpred ``EitherEx true
```
{name}`Decided` is impredicative due to the constructor {name Decided.counterexample}`counterexample`.
The one field on {name Decided.true}`true` is a proof.
```lean
inductive Decided (p : Nat → Prop) : Prop where
  | true (all_true : ∀n, p n)
  | counterexample (n : Nat) (is_counter : ¬p n)
```
```lean  -show -keep
#eval checkImpred ``Decided true
```
:::



# Recursors
%%%
tag := "recursors"
%%%

Every inductive type is equipped with a {tech}[recursor].
The recursor is completely determined by the signatures of the type constructor and the constructors.
Recursors have function types, but they are primitive and are not definable using `fun`.

## Recursor Types
%%%
tag := "recursor-types"
%%%

:::paragraph
The recursor takes the following parameters:
: The inductive type's {tech}[parameters]

  Because parameters are consistent, they can be abstracted over the entire recursor.

: The {deftech}_motive_

  The motive determines the type of an application of the recursor.
  The motive is a function whose arguments are the type's indices and an instance of the type with these indices instantiated.
  The specific universe for the type that the motive determines depends on the inductive type's universe and the specific constructors—see the section on {ref "subsingleton-elimination"}[large elimination] for details.

: A {deftech}_minor premise_ for each constructor

  For each constructor, the recursor expects a function that satisfies the motive for an arbitrary application of the constructor.
  Each minor premise abstracts over all of the constructor's parameters.
  If the constructor's parameter's type is the inductive type itself, then the minor premise additionally takes a parameter whose type is the motive applied to that parameter's value—this will receive the result of recursively processing the recursive parameter.

: The {deftech}_major premise_, or target

  Finally, the recursor takes an instance of the type as an argument, along with any index values.

The result type of the recursor is the motive applied to these indices and the major premise.
:::

:::example "The recursor for {lean}`Bool`"
{lean}`Bool`'s recursor {name}`Bool.rec` has the following parameters:

 * The motive computes a type in any universe, given a {lean}`Bool`.
 * There are minor premises for both constructors, in which the motive is satisfied for both {lean}`false` and {lean}`true`.
 * The major premise is some {lean}`Bool`.

The return type is the motive applied to the major premise.

```signature
Bool.rec.{u} {motive : Bool → Sort u}
  (false : motive false)
  (true : motive true)
  (t : Bool) : motive t
```
:::

::::example "The recursor for {lean}`List`"
{lean}`List`'s recursor {name}`List.rec` has the following parameters:

:::keepEnv
```lean -show
axiom α.{u} : Type u
```

 * The parameter {lean}`α` comes first, because the motive, minor premises, and major premise need to refer to it.
 * The motive computes a type in any universe, given a {lean}`List α`. There is no connection between the universe levels `u` and `v`.
 * There are minor premises for both constructors:
    - The motive is satisfied for {name}`List.nil`
    - The motive should be satisfiable for any application of {name}`List.cons`, given that it is satisfiable for the tail. The extra parameter `motive tail` is because `tail`'s type is a recursive occurrence of {name}`List`.
 * The major premise is some {lean}`List α`.
:::

Once again, the return type is the motive applied to the major premise.

```signature
List.rec.{u, v} {α : Type v} {motive : List α → Sort u}
  (nil : motive [])
  (cons : (head : α) → (tail : List α) → motive tail →
    motive (head :: tail))
  (t : List α) : motive t
```
::::

:::::keepEnv
::::example "Recursor with parameters and indices"
Given the definition of {name}`EvenOddList`:
```lean
inductive EvenOddList (α : Type u) : Bool → Type u where
  | nil : EvenOddList α true
  | cons : α → EvenOddList α isEven → EvenOddList α (not isEven)
```


The recursor {name}`EvenOddList.rec` is very similar to that for `List`.
The difference comes from the presence of the index:
 * The motive now abstracts over any arbitrary choice of index.
 * The minor premise for {name EvenOddList.nil}`nil` applies the motive to {name EvenOddList.nil}`nil`'s index value `true`.
 * The minor premise {name EvenOddList.cons}`cons` abstracts over the index value used in its recursive occurrence, and instantiates the motive with its negation.
 * The major premise additionally abstracts over an arbitrary choice of index.

```signature
EvenOddList.rec.{u, v} {α : Type v}
  {motive : (isEven : Bool) → EvenOddList α isEven → Sort u}
  (nil : motive true EvenOddList.nil)
  (cons : {isEven : Bool} →
    (head : α) →
    (tail : EvenOddList α isEven) → motive isEven tail →
    motive (!isEven) (EvenOddList.cons head tail)) :
  {isEven : Bool} → (t : EvenOddList α isEven) → motive isEven t
```
::::
:::::

When using a predicate (that is, a function that returns a {lean}`Prop`) for the motive, recursors express induction.
The minor premises for non-recursive constructors are the base cases, and the additional arguments supplied to minor premises for constructors with recursive arguments are the induction hypotheses.

### Large Elimination
%%%
tag := "subsingleton-elimination" -- This tag name is preserved for permalinks
%%%

Proofs in Lean are computationally irrelevant.
In other words, having been provided with *some* proof of a proposition, it should be impossible for a program to check *which* proof it has received.
This is reflected in the types of recursors for inductive types.
When an inductive type might be a proposition (that is, there exists an instantiation of its {tech}[universe parameters] that causes its resulting {tech}[universe] to be {lean}`Prop`), its recursor is subject to certain restrictions.
For these types, if there's more than one potential proof of the proposition, then the motive can only return another {lean}`Prop`.
This restriction applies to all instantiations of the universe parameters.

:::paragraph
If the type is structured such that there's only at most one proof anyway, then the motive may return a type in _any_ universe.
This is called {deftech}_large elimination_, because the type is eliminated into a larger universe.
{margin}[
  In some research communities, _large elimination_ means computing a type from data.
  Here, the term refers to computing anything other than a proof from a proof.
]
A proposition or predicate supports large elimination if it is not mutually defined with other propositions or predicates and any of the following hold:

: It has no constructors

  Constructorless propositions are false.
  They support large elimination because there can never actually be a proof that a program might inspect.

: It supports structure η

  Types that support {tech}[structure η] are not recursive and not {tech (key := "impredicative inductive")}[impredicative].
  They also support {ref "inductive-projection"}[projections].
  In other words, they are products of proofs; because each proof is itself definitionally irrelevant, the entire type is.

: It supports K-like reduction

  {tech}[K-like] types manifestly have only one proof: terms are replaced with the constructor when possible.
  They are the only {tech}[indexed families] that allow large elimination.

A consequence of these criteria is that large elimination is not supported for any proposition or predicate with more than one constructor.
:::



:::example "{lean}`True` supports large elimination"
{lean}`True` is {tech}[K-like] and supports {tech}[structure η].
It thus supports large elimination for two reasons.
Its recursor has the following signature:
```signature
True.rec.{u} {motive : True → Sort u}
  (intro : motive True.intro)
  (t : True) : motive t
```
:::

:::example "{lean}`False` supports large elimination"
{lean}`False` supports large elimination because it has no constructors.
Its recursor has the following signature:
```signature
False.rec.{u} (motive : False → Sort u) (t : False) : motive t
```
Note that the motive is an explicit parameter.
This is because it is not mentioned in any further parameters' types, so it could not be solved by unification.
:::


:::example "{name}`And` supports large elimination"
{lean}`And` supports {tech}[structure η] and thus large elimination.
Its recursor has the following signature:
```signature
And.rec.{u} {a b : Prop} {motive : a ∧ b → Sort u}
  (intro : (left : a) → (right : b) → motive (And.intro left right))
  (t : a ∧ b) : motive t
```
:::

:::example "{name}`Or` does not support large elimination"
{lean}`Or` does not support large elimination because it has two constructors.
Its recursor has the following signature:
```signature
Or.rec {a b : Prop} {motive : a ∨ b → Prop}
  (inl : ∀ (h : a), motive (.inl h))
  (inr : ∀ (h : b), motive (.inr h))
  (t : a ∨ b) : motive t
```
The motive's type indicates that {name}`Or.rec` can only be used to produce proofs.
A proof of a disjunction can be used to prove something else, but there's no way for a program to inspect _which_ of the two disjuncts was true and was used for the proof.
:::

:::example "{name}`Eq` supports large elimination"
{lean}`Eq` supports large elimination because it supports {tech}[K-like reduction].
```signature
Eq.refl.{u} {α : Sort u} (x : α) : Eq x x
```

Its recursor has the following signature:
```signature
Eq.rec.{u, v} {α : Sort v} {x : α}
  {motive : (y : α) → x = y → Sort u}
  (refl : motive x (.refl x))
  {y : α} (t : x = y) : motive y t
```
This means that proofs of equality can be used to rewrite the types of non-propositions.
:::

:::example "{name}`Exists` does not support large elimination"
Existential quantification does not support large elimination because it is {tech (key := "impredicative inductive")}[impredicative], and thus does not support {tech}[structure η].

Its recursor has the following signature:
```signature
Exists.rec.{u}
  {α : Sort u} {p : α → Prop}
  {motive : Exists p → Prop}
  (intro : ∀ (w : α) (h : p w), motive ⟨w, h⟩)
  (t : Exists p) : motive t
```
This means that the value of the witness can be used only in further proofs.
:::


:::example "Universe-polymorphic {lean}`Bool`"
This version of {lean}`Bool` can be in any universe:
```lean
inductive PBool : Sort u where
  | true
  | false
```
In particular, it might be a {lean}`Prop`.
Thus, it is subject to restrictions on large elimination.
{name}`PBool` has two constructors, so it does not support large elimination, and its recursor can only target propositions:
```signature
PBool.rec.{u} {motive : PBool.{u} → Prop}
  (true : motive PBool.true)
  (false : motive PBool.false)
  (t : PBool.{u}) : motive t
```
As a result, a {name}`PBool` in {lean}`Type` can't be converted to a {lean}`Bool`:
```lean +error (name := PBool)
def PBool.toBool : PBool.{1} → Bool :=
  PBool.rec (motive := fun _ => Bool) Bool.true Bool.false
```
```leanOutput PBool
Type mismatch
  Bool
has type
  Type
of sort `Type 1` but is expected to have type
  Prop
of sort `Type`
```
:::


## Reduction
%%%
tag := "iota-reduction"
%%%


In addition to adding new constants to the logic, inductive type declarations also add new reduction rules.
These rules govern the interaction between recursors and constructors; specifically recursors that have constructors as their major premise.
This form of reduction is called {deftech}_ι-reduction_ (iota reduction){index}[ι-reduction]{index (subterm:="ι (iota)")}[reduction].

When the recursor's major premise is a constructor with no recursive parameters, the recursor application reduces to an application of the constructor's minor premise to the constructor's arguments.
If there are recursive parameters, then these arguments to the minor premise are found by applying the recursor to the recursive occurrence.

### K-Like Reduction
%%%
tag := "k-like-reduction"
%%%
Some propositions support an additional form of reduction called {deftech}_K-like reduction_, in which arbitrary proofs are rewritten to their constructor prior to ι-reduction.
Inductive types that support this kind of reduction are called {deftech}_K-like_ types.
{margin}[
  K-like reduction is named after Streicher's Axiom K{citep streicher1993}[], which was originally formulated for equality; see {ref "UIP"}[uniqueness of equality proofs].
  The general rule of K-like reduction generalizes the axiom to any type that satisfies the criteria presented here, rather than only applying to a pre-selected notion of equality.
]
An inductive type is K-like if the following hold:
* it is not mutually defined with other inductive types
* the resulting universe is {lean}`Prop` for every assignment of its universe variables
* it has precisely one constructor
* the constructor has no fields (that is, all of its arguments are parameters)

If a proposition is K-like, all proofs of it that occur as the major premise of its recursor are rewritten to its constructor when the constructor's type is {tech (key := "definitional equality")}[definitionally equal] to that of the major premise.
After this, ι-reduction proceeds as usual.

:::example "K-Like Reduction"
The recursor for the equality type {name}`Eq.rec` has the following type:
```signature
Eq.rec.{u, v}
  {α : Sort v} {a : α}
  {motive : (b : α) → a = b → Sort u}
  (refl : motive a rfl)
  {b : α} (t : a = b) :
  motive b t
```

```lean -show
set_option pp.notation false
set_option pp.all true
set_option format.width 70
```

When applied to {name}`Eq.refl`, ι-reduction can occur.
This can be observed using the {keywordOf Lean.Parser.Command.reduce}`#reduce` command:
```lean (name := reflIota)
#reduce
  Eq.rec (α := Nat) (motive := fun _ _ => String) "done" (Eq.refl 5)
```
```leanOutput reflIota
"done"
```
Unlike inductive types that are not K-like, reduction can also occur when the proof is not a constructor.
Ordinarily, replacing the proof with a bound variable results in a term that does not reduce:
```lean (name := reflNoIota)
#reduce fun (x y : Nat) (p : x = y) =>
  Eq.rec (α := Nat) (motive := fun _ _ => String) "done" p
```
```leanOutput reflNoIota
fun (x y : Nat) (p : @Eq.{1} Nat x y) =>
  @Eq.rec.{1, 1} Nat x (fun (x_1 : Nat) (x : @Eq.{1} Nat x x_1) => String) "done" y p
```
```lean -show
variable (x y : Nat)
```
The K-like reduction rule is not applicable here because the type of {name}`Eq.refl` is not definitionally equal to {lean}`x = y`.
However, a similar reduction in which the two sides of the equation are definitionally equal causes K-like reduction to replace the proof with {name}`Eq.refl`, which in turn is subject to ι-reduction:
```lean (name := reflKLike)
#reduce fun (x : Nat) (p : x = x) =>
  Eq.rec (α := Nat) (motive := fun _ _ => String) "done" p
```
```leanOutput reflKLike
fun (x : Nat) (p : @Eq.{1} Nat x x) => "done"
```
:::

```lean -show
open Lean Elab Command
def checkKLike (t : Name) (expected? : Option Bool := none) : CommandElabM Unit := do
  let some ci := (← getEnv).find? t
    | logError m!"not found"; return
  match ci with
  | .inductInfo i =>
    if let some expected := expected? then
      if i.isK == expected then return
      else logError m!"`{.ofConstName t}` is {if expected then m!"not " else m!""}k-like"
    else
      logInfo <| m!"`{.ofConstName t}` is {if i.isK then m!"" else m!"not "}k-like"
  | _ => logError m!"not inductive"; return

```

:::example "K-Like and Non-K-Like Types"
The paradigmatic K-like type is {name}`Eq`.
The {ref "HEq"}[heterogeneous equality] type {name}`HEq` is also K-like.

Special-purpose equality types are typically also K-like.
{name}`IsZero`, {name}`IsEmpty`, and {name}`Image` are essentially specializations of equality to specific values:
```lean
inductive IsZero : Nat → Prop where
  | isZero : IsZero 0

inductive IsEmpty : List α → Prop where
  | isEmpty : IsEmpty []

inductive IsEmptyVector : Vector α n → Prop where
  | isEmpty : IsEmptyVector #v[]

inductive Image (f : α → β) (a : α) : β → Prop
  | isImage : Image f a (f a)
```
```lean -show -keep
#eval checkKLike ``IsZero true
#eval checkKLike ``IsEmpty true
#eval checkKLike ``IsEmptyVector true
#eval checkKLike ``Image true
```
Each of these types can be encoded using {name}`Eq`.

```lean
def IsZero' (n : Nat) : Prop := n = 0

def IsEmpty' (xs : List α) : Prop := xs = []

def Image' (f : α → β) (a : α) (b : β) : Prop := b = f a
```
In some cases, the encoding requires tracking equations for multiple indices:
```lean
def IsEmptyVector' (xs : Vector α n) : Prop :=
  (p : n = 0) ×' (p ▸ xs = #v[])
```

The following types are not K-like, because their constructors require fields in order to instantiate the {tech}[index]:
```lean
inductive IsSucc : Nat → Prop where
  | isSucc : IsSucc (n + 1)

inductive IsCons : List α → Prop where
  | isCons : IsCons (x :: xs)
```
```lean -show -keep
#eval checkKLike ``IsSucc false
#eval checkKLike ``IsCons false
```
Encoding these types using {name}`Eq` would require existential quantification:
```lean
def IsSucc' (n : Nat) : Prop := ∃ n', n = n' + 1

def IsCons' (ys : List α) : Prop := ∃ x xs, ys = x :: xs
```
:::

## Projections
%%%
tag := "inductive-projection"
%%%

Lean's core theory has a built-in {deftech}_projection_ operator.
This operator can be used with some single-constructor inductive types, where it extracts the contents of one of the constructor's fields.
Unlike recursors, projections are not type- or field-specific constants; the projection operator is built in to the theory.
Projections can be equivalently defined using the type's {tech}[recursor], but the definition with the recursor is much larger.

The projection operator is distinct from the projections that are automatically defined for {ref "structures"}[structures].
Structure projections are constants; while they are typically defined using the projection operator, this is an implementation detail.

:::paragraph
An inductive type supports projections when all of the following conditions hold:

* It has exactly one constructor
* It has no {tech (key := "index")}[indices]
* It is not {tech (key := "impredicative inductive")}[impredicative]

Recursive types that satisfy these requirements support projections.
:::



:::example "Projections and Recursors"

This type supports projections:
```lean
structure SameBool where
  x : Bool
  y : Bool
  x_eq_y : x = y
```

Setting {option}`pp.raw` to {name}`true` causes Lean's output to distinguish between the projections defined for a structure and the built-in projection operator.
The defined projections show up as function calls, while the primitive projections are displayed using numbered field notation.
Here, the defined projection {name}`SameBool.x` is applied as a function:
```lean (name := projFn)
set_option pp.raw true

#check SameBool.mk true true rfl |>.x
```
```leanOutput projFn
SameBool.x (SameBool.mk Bool.true Bool.true (rfl.{1} Bool Bool.true)) : Bool
```
Its definition, however, uses the numbered field:
```lean (name := primProj)
#print SameBool.x
```
```leanOutput primProj
@[reducible] def SameBool.x : SameBool -> Bool :=
fun (self : SameBool) => self.1
```

```lean -show
set_option linter.unusedVariables false
```

The projection could also be defined using the recursor, but the result is much larger:
```lean (name := recProj)
noncomputable def SameBool.x' (self : SameBool) : Bool :=
  SameBool.rec (motive := fun s => Bool) (fun x y p => x) self

#print SameBool.x'
```
```leanOutput recProj
def SameBool.x' : SameBool -> Bool :=
fun (self : SameBool) => SameBool.rec.{1} (fun (s : SameBool) => Bool) (fun (x : Bool) (y : Bool) (p : Eq.{1} Bool x y) => x) self
```

Due to {tech (key := "η-equivalence")}[η-equality] for functions and product types, the two versions are {tech (key := "definitional equality")}[definitionally equal]:
```lean
example : SameBool.x = SameBool.x' := by rfl
```
:::

```lean -show
open Lean Elab Command
def checkProj (t : Name) : CommandElabM Unit := do
  let some ci := (← getEnv).find? t
    | logError m!"not found"; return
  match ci with
  | .inductInfo i =>
    logInfo <| m!"`{.ofConstName t}` " ++
      if i.hasProjections then m!"has projections" else m!"does not have projections"
  | _ => logError m!"not inductive"; return

/-- info: `Bool` does not have projections -/
#guard_msgs in
#eval checkProj ``Bool

/-- info: `Empty` does not have projections -/
#guard_msgs in
#eval checkProj ``Empty

/-- info: `Prod` has projections -/
#guard_msgs in
#eval checkProj ``Prod

/-- info: `Subtype` has projections -/
#guard_msgs in
#eval checkProj ``Subtype

/-- info: `Eq` does not have projections -/
#guard_msgs in
#eval checkProj ``Eq
```

:::example "Types Without Projections"

Neither {name}`Bool` nor {name}`Empty` supports projections because they have the wrong number of constructors.
Only inductive types with exactly one constructor support projections, but {name}`Bool` has two constructors and {name}`Empty` has none.

Types with parameters may have projections.
{name}`Subtype` has projections, as does {name}`AnyNat`:
```lean
inductive AnyNat (n : Nat) : Prop where
  | mk : AnyNat n
```
```lean -show -keep
/-- info: `AnyNat` has projections -/
#guard_msgs in
#eval checkProj ``AnyNat
```
However, types with {tech (key := "index")}[indices] do not support projections.
This includes both {name}`Eq` and {name}`IndexAnd`:
```lean
inductive IndexAnd (p q : Prop) : Nat → Prop where
  | mk : p → q → IndexAnd p q 47
```
```lean -show -keep
/-- info: `IndexAnd` does not have projections -/
#guard_msgs in
#eval checkProj ``IndexAnd
```
:::

# η Equivalence
%%%
tag := "inductive-eta"
%%%

An inductive type has {deftech}_structure η_ when it is not defined mutually with other inductive types, it is non-recursive, and it supports {ref "inductive-projection"}[projections].
Types with structure η have additional {tech (key := "η-equivalence")}[η-equality] rules for reduction and {tech}[definitional equality].
Because impredicative types do not support projections, they do not have structure η.

When a type supports structure η, then every element of the type is equal to the constructor applied to the projections.
More formally, if a type `S` that supports structure η has `n` projections and constructor `S.mk`, then any `v : S` is definitionally equal to `S.mk v.1 … v.n`, which is called the {deftech}_η-expansion_ of `v`.

If the major premise of the recursor of a type with structure eta is not an application of the constructor, η-expansion is performed, after which the major premise is an application of the constructor.
This permits ι-reduction.
This process can replace applications of recursors with uses of projections.

```lean -show
open Lean Elab Command
def checkHasEta (t : Name) (expected? : Option Bool := none) : CommandElabM Unit := do
  let some ci := (← getEnv).find? t
    | logError m!"not found"; return
  match ci with
  | .inductInfo i =>
    if let some expected := expected? then
      if i.hasEta == expected then return
      else logError m!"`{.ofConstName t}` {if expected then m!"does not have" else m!"has"} η"
    else
      logInfo <| m!"`{.ofConstName t}` {if i.hasEta then m!"has" else m!"does not have"} η"
  | _ => logError m!"not inductive"; return

```

:::example "Structure η"
The product type {name}`Prod` has structure η:
```lean
example (p : Nat × String) : p = (p.fst, p.snd) := by rfl
```
Reduction also includes η-expansion.
When the recursor's major premise is not an application of {name}`Prod.mk`, the major premise is η-expanded, which results in ι-reduction to a term with the {ref "inductive-projection"}[projections]:
```lean (name := reduceEta)
#reduce
  fun (p : Nat × String) =>
    Prod.rec (motive := fun _ => String × Nat) (fun x y => (y, x)) p
```
```leanOutput reduceEta
fun p => (p.2, p.1)
```

```lean -show -keep
#eval checkHasEta ``Prod true
#eval checkHasEta ``PUnit true -- TODO this will change soon, check for text that refers to it
```

The type {name}`R` is recursive, and thus doesn't support {tech}[structure η].
It does, however, support projections.
```lean
inductive R (α : Sort u) : Sort (max u 1) where
  | mk : α → R α → R α
```
```lean -show -keep
#eval checkHasEta ``R false
/-- info: fun x => x.1 : R Nat → Nat -/
#guard_msgs in
#check fun (x : R Nat) => x.1
```

:::


# Well-Formedness Requirements
%%%
tag := "well-formed-inductives"
%%%

Inductive type declarations are subject to a number of well-formedness requirements.
These requirements ensure that Lean remains consistent as a logic when it is extended with the inductive type's new rules.
They are conservative: there exist potential inductive types that do not undermine consistency, but that these requirements nonetheless reject.

## Universe Levels
%%%
tag := "inductive-type-universe-levels"
%%%

Type constructors of inductive types must either inhabit a {tech}[universe] or a function type whose return type is a universe.
Each constructor must inhabit a function type that returns a saturated application of the inductive type.
If the inductive type's universe is {lean}`Prop`, then there are no further restrictions on universes, because {lean}`Prop` is {tech}[impredicative].
If the universe is not {lean}`Prop`, then the following must hold for each parameter to the constructor:
 * If the constructor's parameter is a parameter (in the sense of parameters vs indices) of the inductive type, then this parameter's type may be no larger than the type constructor's universe.
 * All other constructor parameters must be smaller than the type constructor's universe.

:::::keepEnv
::::example "Universes, constructors, and parameters"
{lean}`Either` is in the greater of its arguments' universes, because both are parameters to the inductive type:
```lean
inductive Either (α : Type u) (β : Type v) : Type (max u v) where
  | inl : α → Either α β
  | inr : β → Either α β
```

{lean}`CanRepr` is in a larger universe than the constructor parameter `α`, because `α` is not one of the inductive type's parameters:
```lean
inductive CanRepr : Type (u + 1) where
  | mk : (α : Type u) → [Repr α] → CanRepr
```

Constructorless inductive types may be in universes smaller than their parameters:
```lean
inductive Spurious (α : Type 5) : Type 0 where
```
It would, however, be impossible to add a constructor to {name}`Spurious` without changing its levels.
::::
:::::

## Strict Positivity
%%%
tag := "strict-positivity"
%%%


All occurrences of the type being defined in the types of the parameters of the constructors must be in {deftech}_strictly positive_ positions.
A position is strictly positive if it is not in a function's argument type (no matter how many function types are nested around it) and it is not an argument of any expression other than type constructors of inductive types.
This restriction rules out unsound inductive type definitions, at the cost of also ruling out some unproblematic ones.

:::::example "Non-strictly-positive inductive types"
::::keepEnv
:::keepEnv
The type `Bad` would make Lean inconsistent if it were not rejected:
```lean (name := Bad) +error
inductive Bad where
  | bad : (Bad → Bad) → Bad
```
```leanOutput Bad
(kernel) arg #1 of 'Bad.bad' has a non positive occurrence of the datatypes being declared
```
:::

:::keepEnv
```lean -show
axiom Bad : Type
axiom Bad.bad : (Bad → Bad) → Bad
```
This is because it would be possible to write a circular argument that proves {lean}`False` under the assumption {lean}`Bad`.
{lean}`Bad.bad` is rejected because the constructor's parameter has type {lean}`Bad → Bad`, which is a function type in which {lean}`Bad` occurs as an argument type.
:::

:::keepEnv
This declaration of a fixed point operator is rejected, because `Fix` occurs as an argument to `f`:
```lean (name := Fix) +error
inductive Fix (f : Type u → Type u) where
  | fix : f (Fix f) → Fix f
```
```leanOutput Fix
(kernel) arg #2 of 'Fix.fix' contains a non valid occurrence of the datatypes being declared
```
:::

`Fix.fix` is rejected because `f` is not a type constructor of an inductive type, but `Fix` itself occurs as an argument to it.
In this case, `Fix` is also sufficient to construct a type equivalent to `Bad`:
```lean -show
axiom Fix : (Type → Type) → Type
```
```lean
def Bad : Type := Fix fun t => t → t
```
::::
:::::




# Constructions for Termination Checking
%%%
tag := "recursor-elaboration-helpers"
%%%

In addition to the type constructor, constructors, and recursors that Lean's core type theory prescribes for inductive types, Lean constructs a number of useful helpers.
First, the equation compiler (which translates recursive functions with pattern matching in to applications of recursors) makes use of these additional constructs:
 * `recOn` is a version of the recursor in which the major premise is prior to the minor premise for each constructor.
 * `casesOn` is a version of the recursor in which the major premise is prior to the minor premise for each constructor, and recursive arguments do not yield induction hypotheses. It expresses case analysis rather than primitive recursion.
 * `below` computes a type that, for some motive, expresses that _all_ inhabitants of the inductive type that are subtrees of the major premise satisfy the motive. It transforms a motive for induction or primitive recursion into a motive for strong recursion or strong induction.
 * `brecOn` is a version of the recursor in which `below` is used to provide access to all subtrees, rather than just immediate recursive parameters. It represents strong induction.
 * `noConfusion` is a general statement from which injectivity and disjointness of constructors can be derived.
 * `noConfusionType` is the motive used for `noConfusion` that determines what the consequences of two constructors being equal would be. For separate constructors, this is {lean}`False`; if both constructors are the same, then the consequence is the equality of their respective parameters.

These constructions follow the description in {citet constructionsOnConstructors}[].

For {tech}[well-founded recursion], it is frequently useful to have a generic notion of size available.
This is captured in the {name}`SizeOf` class.

{docstring SizeOf}
