/-
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Joachim Breitner
-/
import VersoManual

import Manual.Meta

import Verso.Code.External

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option guard_msgs.diff true

open Verso.Code.External (lit)

open Lean (Syntax SourceInfo)

#doc (Manual) "Validating a Lean Proof" =>
%%%
file := "ValidatingProofs"
tag := "validating-proofs"
number := false
htmlSplit := .never
%%%

This section discusses how to validate a proof expressed in Lean.

Depending on the circumstances, additional steps may be recommended to rule out misleading proofs.
In particular, it matters a lot whether one is dealing with an {tech}[honest] proof attempt, and needs protection against only benign mistakes, or a possibly-{tech}[malicious] proof attempt that actively tries to mislead.

In particular, we use {deftech}_honest_ when the goal is to create a valid proof.
This allows for mistakes and bugs in proofs and meta-code (tactics, attributes, commands, etc.), but not for code that clearly only serves to circumvent the system (such as using the {option}`debug.skipKernelTC`).
Note that the {keyword}`unsafe` marker on API functions is unrelated to whether this API can be used in an dishonest way.

In contrast, we use {deftech}_malicious_ to describe code that goes out of its way to trick or mislead the user, exploit bugs or compromise the system.
This includes un-reviewed AI-generated proofs and programs.

Furthermore it is important to distinguish the question “does the theorem have a valid proof” from “what does the theorem statement mean”.
Lean can establish that a statement has been proven, but not whether it is the intended statement.

Below, an escalating sequence of checks are presented, with instructions on how to perform them, an explanation of what they entail and the mistakes or attacks they guard against.
If there's a chance that a purported proof may be {tech}[malicious], we recommend always using {ref "validating-comparator"}[{executable}`comparator`] to check it.

# The Blue Double Check Marks
%%%
tag := "validating-blue-check-marks"
%%%

In regular everyday use of Lean, it suffices to check the blue double check marks next to the theorem statement for assurance that the theorem is proved.

## Instructions

While working interactively with Lean, once the theorem is proved, blue double check marks appear in the gutter to the left of the code.

:::figure "A double blue check mark"
![A theorem with double blue check marks appearing in the editor gutter](/static/screenshots/doublecheckmarks.png)
:::

## Significance

The blue ticks indicate that the theorem statement has been successfully elaborated, according to the syntax and type class instances defined in the current file and its imports, and that the Lean kernel has accepted a proof of that theorem statement that follows from the definitions, theorems and axioms declared in the current file and its imports.

## Trust

This check is meaningful if one believes the formal theorem statement corresponds to its intended informal meanings and trusts the authors of the imported libraries to be {tech}[honest], that they checked that the theorems in their libraries express their intended informal meanings, and that no unsound axioms have been declared and used.

## Protection

:::listBullet "🛡️"
This check protects against

* Incomplete proof (missing goals, tactic error) *of the current theorem*
* Explicit use of {lean}`sorry` *in the current theorem*
* {tech}[Honest] bugs in meta-programs and tactics
* Proofs still being checked in the background
:::

## Comments

In the Visual Studio Code extension settings, the symbol can be changed.
Editors other than VS Code may have a different indication.

Running {lake}`build`{lit}` +Module`, where {lit}`Module` refers to the file containing the theorem, and observing success without error messages or warnings provides the same guarantees.

# Printing Axioms
%%%
tag := "validating-printing-axioms"
%%%

The blue double check marks appear  even when there are explicit uses of {lean}`sorry` or incomplete proofs in the dependencies of the theorem.
Because both {lean}`sorry` and incomplete proofs are elaborated to axioms, their presence can be detected by listing the axioms that a proof relies on.

## Instructions

:::keepEnv
```lean -show
inductive TheoremStatement : Prop where | intro
theorem thmName : TheoremStatement := .intro
```

Write {leanCommand}`#print axioms thmName` after the theorem declaration, with {lean}`thmName` replaced by the name of the theorem and check that it reports only the built-in axioms {name}`propext`, {name}`Classical.choice`, and {name}`Quot.sound`.

:::

:::example "Printing the Axioms of a Theorem"
This theorem states that adding zero to each element of a list of numbers results in the same list:
```lean
theorem map_zero_add (xs : List Nat) :
    xs.map (0 + ·) = xs := by
  simp
```
The proof found by {tactic}`simp` relies on two of the three standard axioms:
```lean (name := printAxMapZeroAdd)
#print axioms map_zero_add
```
```leanOutput printAxMapZeroAdd
'map_zero_add' depends on axioms: [propext, Quot.sound]
```


```lean -show
set_option trustEvalAsAxioms true
```
This theorem uses both {tactic}`native_decide` and {tactic}`sorry`:
```lean
theorem sums :
    (List.range 1_001).sum = 500_500 ∧
    (List.range 101).sum = 5_050 := by
  constructor
  · native_decide
  · sorry
```
Both are visible in the axiom list:
```lean (name := printAxSums)
#print axioms sums
```
```leanOutput printAxSums
'sums' depends on axioms: [sorryAx, sums._native.native_decide.ax_1]
```
:::

## Significance

This command prints the set of axioms used by the theorem and the theorems it depends on.
The three axioms above are standard axioms of Lean's logic, and benign.

* If {name}`sorryAx` is reported, then this theorem or one of its dependencies uses {lean}`sorry` or is otherwise incomplete.
* If axioms with {lit}`_native` in their names are reported, then {ref "validating-trustCompiler"}[native evaluation] is used.
* Any other axiom means that a custom axiom was declared and used, and the theorem is only valid relative to the soundness of these axioms.

## Trust

This check is meaningful if one believes the formal theorem statement corresponds to its intended informal meanings and one trusts the authors of the imported libraries to be {tech}[honest].

## Protection

:::listBullet "🛡️"
(In addition to the list above)

* Incomplete proofs
* Explicit use of {lean}`sorry`
* Custom axioms
:::

# Re-Checking Proofs
%%%
tag := "validating-lean4checker"
%%%

There is a small class of bugs and some dishonest ways of presenting proofs that can be caught by re-checking the proofs that are stored in {tech}[`.olean` files] when building the project.

## Instructions

Run {lake}`check` in your project root.
This builds the project in a sandbox and re-checks its proofs using {executable}`leanchecker`, which invokes Lean's default kernel on a JSON representation of the declarations and proofs in the project.
The {lakeOpt}`--paranoid` flag causes the check to be run using every {ref "external-kernels"}[included kernel], instead of just {executable}`leanchecker`.

::::example "Re-Checking an Unchecked Theorem"
:::lakeSession
```toml -show
name = "unchecked"
defaultTargets = ["Unchecked"]

[[lean_lib]]
name = "Unchecked"
```
This module includes a dishonest presentation of a proof.
It uses a metaprogram to add an incorrect “theorem” named {lit}`falseIsTrue` to the environment.
A debugging option called {option}`debug.skipKernelTC` causes the kernel check to be skipped when {name}`falseIsTrue` it is added:
```lean (file := "Unchecked.lean")
module
meta import Lean.AddDecl

open Lean in
set_option debug.skipKernelTC true in
run_meta
  addDecl <| .thmDecl {
    name := `falseIsTrue
    levelParams := []
    type := mkConst ``False
    value := mkConst ``True.intro
  }

public theorem oops : False := falseIsTrue

/--
info: 'oops' does not depend on any axioms
-/
#guard_msgs in
#print axioms oops
```
```lakeCmd "lake update" +ignoreOutput -show
```
Lean accepts the module.
Running {lake}`check` builds the project, exports it, and replays the export through the kernel, which rejects it:
```lakeCmd "env LAKE_ARTIFACT_CACHE=false lake check --inadvisably-no-sandbox" +error (display := "lake check") (hide := "WARNING: Sandbox disabled")
Resolving dependencies
Building and exporting
Uses axioms: propext, Classical.choice, Quot.sound
Running Lean default kernel on the solution
Lean default kernel rejected the solution
✔ [3/5] Built Unchecked
error: Lean default exited with 1
```
:::
::::

## Significance

Internally, {lake}`check` carries out the following steps:
 1. It begins by building the project's {tech}[`.olean` files] in a sandbox.
 2. In a separate sandbox, it uses the {executable}`leanexport` tool to produce a {ref "export-format"}[well-defined JSON representation] of Lean declarations and proofs from the {tech}[`.olean` files].
 3. In yet another sandbox, it uses the {executable}`leanchecker` tool to read these exported values and re-checks them using the Lean kernel. In {lakeOpt}`--paranoid` mode, it additionally checks the exported values with {ref "external-kernels"}[external kernels].

This ensures that the kernel was not bypassed by dishonest language extensions.
In addition, the {lakeOpt}`--paranoid` ensures that the proof is accepted by all the included kernels, greatly reducing the risk that it might rely on a previously-unknown kernel implementation bug.

## Trust

This check is meaningful if one believes the formal theorem statement corresponds to its intended informal meanings and believes the authors of the imported libraries to not be very cunningly {tech}[malicious], and to neither compromise the user’s system nor use Lean’s extensibility to change the interpretation of the theorem statement.

## Protection

:::listBullet "🛡️"
(In addition to the list above)

* Bugs in Lean’s core handling of the kernel’s state (e.g. due to parallel proof processing, or import handling)
* Meta-programs or tactics intentionally bypassing that state (e.g. using low-level functionality to add unchecked theorems)
:::

## Comments

Lean tactics and other meta-code can perform arbitrary actions when run.
Importing libraries created by a determined {tech}[malicious] attacker and building them without further protection can compromise the user's system, after which no further meaningful checks are possible.

We recommend running {executable}`leanchecker` as part of CI for the additional protection against bugs in Lean's handling of declarations and as a deterrent against simple attacks.
:::TODO
Re-enable this line when it works with the latest version again.

The [lean-action](https://github.com/leanprover/lean-action) GitHub Action provides this functionality by setting `leanchecker: true`.
:::

# Gold Standard: {executable}`comparator` and External Checkers
%%%
tag := "validating-comparator"
%%%

To protect against a seriously {tech}[malicious] proof compromising how Lean interprets a theorem statement or the user's system, additional steps are necessary.
This should only be necessary for high risk scenarios (proof marketplaces, high-reward proof competitions, unaligned AI).

## Instructions

The first step in using {executable}`comparator` is to specify the task that the proof is to be judged against.
This task is called a {tech}_challenge_, and it should be written in a trusted environment.
A challenge is a Lean file that contains the theorem statements for the proofs to be checked.
The challenge file does not contain proofs; instead, each proof to be checked is a {lean}`sorry`.
Definitions that must be written as part of the problem should also be {lean}`sorry`.
The contents of this file and everything it (transitively) imports must either be trusted or manually validated to have the intended meaning.

Another, potentially {tech}[malicious], party can then submit a {tech}_solution_ file which contains the same theorems with proofs.
These proofs may rely on other imported results.
The solution can be judged against the challenge using {lake}`comparator`, which requires a {ref "lake-comparator-config"}[configuration file] that specifies the challenge and solution modules, the theorems to compare, and the axioms that the solution may use.
In a {tech}[malicious] situation it should always be invoked with the {lakeOpt}`--paranoid` flag, which checks the result using several independently-written kernels, as opposed to just Lean's built-in kernel.

::::example "Judging a Solution Against a Challenge"
:::lakeSession
This Lake project contains two libraries, one for the challenge and one for the solution:
```toml
name = "assoc"
defaultTargets = ["Challenge", "Solution"]

[[lean_lib]]
name = "Challenge"

[[lean_lib]]
name = "Solution"
```
The challenge states that addition of natural numbers is associative.
Its proof is {lean}`sorry`, which indicates that the solution should provide a proof:
```lean (file := "Challenge.lean")
theorem add_assoc (x y z : Nat) :
    (x + y) + z = x + (y + z) := by
  sorry
```
The solution states the same theorem and also includes a proof:
```lean (file := "Solution.lean")
theorem add_assoc (x y z : Nat) :
    (x + y) + z = x + (y + z) := by
  induction z with
  | zero => rfl
  | succ z ih => simp only [Nat.add_succ, ih]
```
The configuration file `comparator.json` specifies the challenge and solution modules, the theorem to be judged, and the axioms that the solution may use:
```json (file := "comparator.json")
{
  "challenge_module": "Challenge",
  "solution_module": "Solution",
  "theorem_names": ["add_assoc"],
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]
}
```
```lakeCmd "lake update" +ignoreOutput -show
```

Running {lake}`comparator` in the project builds and exports both modules, compares the statements of the theorem, and replays the solution through the kernel:
```lakeCmd "env LAKE_ARTIFACT_CACHE=false lake comparator --inadvisably-no-sandbox" (display := "lake comparator") (hide := "WARNING: Sandbox disabled")
Resolving dependencies
Building Challenge
⚠ [3/5] Built Challenge
warning: Challenge.lean:1:8: declaration uses `sorry`
Build completed successfully (5 jobs).
Exporting #[Quot, Quot.mk, Quot.lift, Quot.ind, add_assoc, propext, Quot.sound, Classical.choice, Nat.add, Nat.sub, Nat.mul, Nat.pow, Nat.gcd, Nat.div, Nat.mod, Nat.beq, Nat.ble, Nat.land, Nat.lor, Nat.xor, Nat.shiftLeft, Nat.shiftRight, String.ofList, Char.ofNat, List, eagerReduce, Nat, String, String.mk, Char, optParam, autoParam, semiOutParam, outParam, ByteArray, ByteArray.size, ByteArray.getAsNat!, UInt8, UInt8.ofNat, Array, Array.mk] from Challenge
Building Solution
✔ [3/5] Built Solution
Build completed successfully (5 jobs).
Exporting #[Quot, Quot.mk, Quot.lift, Quot.ind, add_assoc, propext, Quot.sound, Classical.choice, Nat.add, Nat.sub, Nat.mul, Nat.pow, Nat.gcd, Nat.div, Nat.mod, Nat.beq, Nat.ble, Nat.land, Nat.lor, Nat.xor, Nat.shiftLeft, Nat.shiftRight, String.ofList, Char.ofNat, List, eagerReduce, Nat, String, String.mk, Char, optParam, autoParam, semiOutParam, outParam, ByteArray, ByteArray.size, ByteArray.getAsNat!, UInt8, UInt8.ofNat, Array, Array.mk] from Solution
Running Lean default kernel on the solution
Lean default kernel accepts the solution
Your solution is okay!
```
:::
::::

## Significance

If the invocation satisfies the {ref "lake-comparator-requirements"}[requirements] for using {lake}`comparator`, a positive judgment by {executable}`comparator` establishes the following facts:

1. The theorem statements of the challenge and solution match exactly, including all transitively used definitions.
   In particular, attempts at cheating in the solution by changing notation are caught.
2. The proofs in the solution are accepted by all configured kernels.
   In particular, tricks like injecting theorems without passing them by the kernel are caught.
3. The proofs in the solution do not use any axioms other than the permitted ones.

{executable}`comparator` builds the proof in a {ref "lake-comparator-sandbox"}[sandboxed environment] to protect against {tech}[malicious] code in the build step.
The proof term is then exported to a serialized format, which is validated in a separate sandbox, out of the reach of possibly-{tech}[malicious] code.
Thus, attempts to cheat by executing malicious metaprograms are prevented by design.

## Trust

This check is meaningful if the invocation of {ref "lake-comparator"}[`lake comparator`] satisfies the {ref "lake-comparator-requirements"}[requirements].
In particular, the theorem statements in the challenge file and everything they (transitively) import must be correct and trusted, and the sandbox used to build the possibly-{tech}[malicious] code must be safe.

## Protection

:::listBullet "🛡️"
(In addition to the list above)

* Actively {tech}[malicious] proofs
* Implementation bugs present in some (but not simultaneously in all) of the used checkers.
:::

## Comments

:::paragraph
The Lean toolchain ships with the following kernels:

* The official Lean kernel.
* The verified kernels [`con-leche`](https://github.com/leanprover/con-leche) and [`con-ron`](https://github.com/leanprover/con-ron), implemented in Lean and Rust, respectively.

Independently developed checkers, such as the partially verified [`lean4lean`](https://github.com/digama0/lean4lean), implemented in Lean, and [`nanoda`](https://github.com/ammkrn/nanoda_lib), implemented in Rust, can be installed separately and added to `comparator`'s {ref "lake-comparator-config"}[configuration].
The [Lean Kernel Arena](https://arena.lean-lang.org/) features more external checkers that can be used manually for even more confidence.
:::

:::TODO
Lean temporarily stopped bundling `lean4lean` and `nanoda` in lean4#16903, until they catch up with the kernel renovation (lean4#14977).
When they are bundled again, replace the paragraph about independently developed checkers with the original list items:

```
* The external, partially verified checker [`lean4lean`](https://github.com/digama0/lean4lean), which is developed independently and implemented in Lean.
* The external checker [`nanoda`](https://github.com/ammkrn/nanoda_lib), which is developed independently and implemented in Rust.
```
:::

# Remaining Issues

When following the gold standard of checking proofs using {executable}`comparator`, some assumptions remain:

* The soundness of Lean’s logic.
* The plumbing provided by the {executable}`comparator` tool is correct.
* The sandbox used by {executable}`comparator` is secure.
* There is no implementation bug affecting all of the used checkers simultaneously.
* No human error or misleading presentation of the theorem statement in the trusted challenge file.
* All {ref "lake-comparator-requirements"}[requirements] for using {executable}`comparator` have been met.

  If there are doubts that the theorem means what it appears to mean, its statement and all referenced definitions must be investigated carefully, in particular with regard to custom notation and type classes.
  Some external checkers offer raw pretty-printing capabilities that are not affected by changes to parser or notation in the source file.

# On `Lean.trustCompiler` (up to Lean 4.28.0)
%%%
tag := "validating-trustCompiler"
%%%

Lean supports proofs by native evaluation.
This is used by the {tactic}`decide`{keywordOf Lean.Parser.Tactic.decide}` +native` tactic or internally by specific tactics ({tactic}`bv_decide` in particular) and produces proof terms that call compiled Lean code to do a calculation that is then trusted by the kernel.

Specific uses wrapped in {tech}[honest] tactics (e.g. {tactic}`bv_decide`) are generally trustworthy.
The trusted code base is larger (it includes Lean's compilation toolchain and library annotations in the standard library), but still fixed and vetted.

In general, native computation ({tactic}`decide`{keywordOf Lean.Parser.Tactic.decide}` +native` or direct use of {lit}`Lean.ofReduceBool`) can be used to create invalid proofs whenever the native evaluation of a term disagrees with the kernel's evaluation.
In particular, for every {attr}`implemented_by`/{attr}`extern` attribute in libraries it becomes part of the trusted code base that the replacement is semantically equivalent.

All these uses show up as an axiom {lit}`Lean.trustCompiler` in {keywordOf Lean.Parser.Command.printAxioms}`#print axioms`.
External checkers ({executable}`leanchecker`, {executable}`comparator`) cannot check such proofs, as they do not have access to the Lean compiler.
When that level of checking is needed, proofs have to avoid using native evaluation.

Since Lean 4.29.0, the {tactic}`decide`{keywordOf Lean.Parser.Tactic.decide}` +native` and {tactic}`bv_decide` tactics introduce one dedicated axiom for each computation that is asserted by native computation.
The {lit}`Lean.trustCompiler` machinery was removed from Lean in version 4.35.0.
