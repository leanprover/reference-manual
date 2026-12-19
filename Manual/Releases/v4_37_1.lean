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

#doc (Manual) "Lean 4.37.1 (2026-12-17)" =>
%%%
tag := "release-v4.37.1"
file := "v4.37.1"
%%%

This point release fixes a crash when running Lean in Linux virtual machines on Apple M4 hosts ([#17227](https://github.com/leanprover/lean4/issues/17227)) by updating the bundled OpenSSL from 4.1.0 to 4.1.1.
