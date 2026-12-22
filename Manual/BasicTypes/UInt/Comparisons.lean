/-
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

import VersoManual

import Manual.Meta

open Manual.FFIDocType

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option verso.docstring.allowMissing true

#doc (Manual) "Comparisons" =>
%%%
tag := "fixed-int-comparisons"
%%%


The operators in this section are rarely invoked by name.
Typically, comparisons operations on fixed-width integers should use the decidability of the corresponding relations, which consist of the equality type {name}`Eq` and those implemented in instances of {name}`LE` and {name}`LT`.

```lean -show
-- Check that all those instances really exist
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let types := [`ISize, `Int8, `Int16, `Int32, `Int64, `USize, `UInt8, `UInt16, `UInt32, `UInt64]
  for t in types do
    elabCommand <| ← `(example : LE $(mkIdent t) := inferInstance)
    elabCommand <| ← `(example : LT $(mkIdent t) := inferInstance)
```

```lean -show
-- Check that all those instances really exist
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let types := [`ISize, `Int8, `Int16, `Int32, `Int64, `USize, `UInt8, `UInt16, `UInt32, `UInt64]
  for t in types do
    elabCommand <| ← `(example (x y : $(mkIdent t):ident) : Decidable (x < y) := inferInstance)
    elabCommand <| ← `(example (x y : $(mkIdent t):ident) : Decidable (x ≤ y) := inferInstance)
    elabCommand <| ← `(example (x y : $(mkIdent t):ident) : Decidable (x = y) := inferInstance)
```


{docstring USize.LE}

{docstring ISize.LE}

{docstring UInt8.LE}

{docstring Int8.LE}

{docstring UInt16.LE}

{docstring Int16.LE}

{docstring UInt32.LE}

{docstring Int32.LE}

{docstring UInt64.LE}

{docstring Int64.LE}

{docstring USize.LT}

{docstring ISize.LT}

{docstring UInt8.LT}

{docstring Int8.LT}

{docstring UInt16.LT}

{docstring Int16.LT}

{docstring UInt32.LT}

{docstring Int32.LT}

{docstring UInt64.LT}

{docstring Int64.LT}

{docstring USize.decEq}

{docstring ISize.decEq}

{docstring UInt8.decEq}

{docstring Int8.decEq}

{docstring UInt16.decEq}

{docstring Int16.decEq}

{docstring UInt32.decEq}

{docstring Int32.decEq}

{docstring UInt64.decEq}

{docstring Int64.decEq}

{docstring USize.decLe}

{docstring ISize.decLe}

{docstring UInt8.decLe}

{docstring Int8.decLe}

{docstring UInt16.decLe}

{docstring Int16.decLe}

{docstring UInt32.decLe}

{docstring Int32.decLe}

{docstring UInt64.decLe}

{docstring Int64.decLe}

{docstring USize.decLt}

{docstring ISize.decLt}

{docstring UInt8.decLt}

{docstring Int8.decLt}

{docstring UInt16.decLt}

{docstring Int16.decLt}

{docstring UInt32.decLt}

{docstring Int32.decLt}

{docstring UInt64.decLt}

{docstring Int64.decLt}
