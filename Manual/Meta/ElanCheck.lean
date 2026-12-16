/-
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

module
public meta import Manual.Meta.ExpectString
public meta import Verso.Doc.Elab.Monad
import Verso.Doc.ArgParse

public section

open Lean Elab
open Verso ArgParse Doc Elab
open SubVerso.Highlighting Highlighted

open Lean.Elab.Tactic.GuardMsgs

namespace Manual

private meta partial def parseOpts [Monad m] [MonadInfoTree m] [MonadLiftT CoreM m] [MonadEnv m] [MonadError m] : ArgParse m (List String) :=
  (.many (.positional `subcommand stringOrIdent))
where
  stringOrIdent : ValDesc m String := {
    get
      | .name x => pure <| x.getId.toString (escape := false)
      | .str x => pure x.getString
      | .num n => throwErrorAt n "Expected string or identifier"
    signature := .String ∪ .Ident
    description := "subcommand"
  }


/--
Check that the output of `elan --help` has not changed unexpectedly
-/
@[code_block_expander elanHelp]
meta def elanHelp : CodeBlockExpander
  | args, str => do
    let sub ← parseOpts.run args
    let args := sub.toArray ++ #["--help"]
    let out ← IO.Process.output {cmd := "elan", args}
    if out.exitCode != 0 then
      throwError
        m!"When running 'elan --help', the exit code was {out.exitCode}\n" ++
        m!"Stderr:\n{out.stderr}\n\nStdout:\n{out.stdout}\n\n"
    let elanOutput := out.stdout

    discard <| expectString "'elan --help' output" str elanOutput (useLine := useLine) (preEq := (·.trimAsciiEnd.copy))

    return #[]
where
  -- Ignore the version spec or empty lines to reduce false positives
  useLine (l : String) : Bool :=
    !l.isEmpty && !"elan ".isPrefixOf l

/--
The directory path that `elanSettings` blocks show in place of the directory in which `elan` runs.
-/
meta def elanSettingsProjectDir : String := "/path/to/project"

/--
Checks that the contents of the block are the `settings.toml` file that an `elan` command writes, and
renders them as code.

The block's arguments are the arguments to `elan`. The command runs with a fresh, empty `ELAN_HOME`
in an empty working directory. In the file that results, the path of the working directory is
replaced with `/path/to/project`. Blank lines and trailing whitespace are ignored when comparing the
file with the block.
-/
@[code_block_expander elanSettings]
meta def elanSettings : CodeBlockExpander
  | args, str => do
    let cmdArgs ← parseOpts.run args
    let settings ← IO.FS.withTempDir fun tmp => do
      let tmp ← IO.FS.realPath tmp
      let home := tmp / "elan"
      let project := tmp / "project"
      IO.FS.createDirAll home
      IO.FS.createDirAll project
      let out ← IO.Process.output {
        cmd := "elan", args := cmdArgs.toArray, cwd := some project,
        env := #[("ELAN_HOME", some home.toString)]
      }
      if out.exitCode != 0 then
        throwError
          m!"When running 'elan {" ".intercalate cmdArgs}', the exit code was {out.exitCode}\n" ++
          m!"Stderr:\n{out.stderr}\n\nStdout:\n{out.stdout}\n\n"
      let contents ← IO.FS.readFile (home / "settings.toml")
      pure <| contents.replace project.toString elanSettingsProjectDir

    discard <| expectString "Elan settings file" str settings
      (useLine := (!·.trimAscii.isEmpty)) (preEq := (·.trimAsciiEnd.copy))

    return #[← ``(Verso.Doc.Block.code $(quote str.getVersoCodeBlock))]
