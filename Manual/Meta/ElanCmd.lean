/-
Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/
module
public import Manual.Meta.CommandSpec
public meta import Manual.Meta.CommandSpec
public import Verso.Doc.ArgParse
public meta import Verso.Doc.Elab.Block
public import VersoManual.Basic
import VersoManual.Docstring

public section


open Verso ArgParse Doc Elab Genre.Manual Html Code Highlighted.WebAssets
open Lean Elab
open SubVerso.Highlighting Highlighted
open Lean.Doc (CodeView)

namespace Manual

structure ElanCommandOptions where
  name : List Name
  spec : StrLit
  -- This only allows one level of subcommand, but it's sufficient for Elan as it is today
  aliases : List Name

meta partial def ElanCommandOptions.parse [Monad m] [MonadError m] : ArgParse m ElanCommandOptions :=
  ElanCommandOptions.mk <$>
    many1 (.positional `name .name) <*>
    (.positional `spec strLit <|>
     (pure (Syntax.mkStrLit ""))) <*>
    .many (.named `alias .name false)

where
  many1 {α} (p : ArgParse m α) : ArgParse m (List α) :=
    (· :: ·) <$> p <*> .many p

  strLit : ValDesc m StrLit := {
    description := "string literal containing a Elan command spec",
    signature := .String,
    get
      | .str s => pure s
      | other => throwError "Expected string, got {repr other}"
  }

def Block.elanCommand (name : String) (aliases : List String) (spec : CommandSpec) : Block where
  name := `Manual.Block.elanCommand
  data := Json.arr #[Json.str name, toJson aliases, toJson spec]

def Inline.elanMeta : Inline where
  name := `Manual.elanMeta
  data := .arr #[.null, .null]

def Inline.elanArgs (hl : Highlighted) : Inline where
  name := `Manual.elanArgs
  data := .arr #[toJson hl, .null]

def Inline.elan : Inline where
  name := `Manual.elan
  data := .null


private partial def addElanMetaInline (name : String) : Doc.Inline Verso.Genre.Manual → Doc.Inline Verso.Genre.Manual
  | .other i xs =>
    if i.name == Inline.elanMeta.name || i.name == `Manual.elanArgs then
      if let Json.arr #[mn, _] := i.data then
        .other {i with data := .arr #[mn, .str <| name.replace " " "~~"]} <| xs.map (addElanMetaInline name)
      else
        .other i <| xs.map (addElanMetaInline name)
    else
      .other i <| xs.map (addElanMetaInline name)
  | .concat xs => .concat <| xs.map (addElanMetaInline name)
  | .emph xs => .emph <| xs.map (addElanMetaInline name)
  | .bold xs => .bold <| xs.map (addElanMetaInline name)
  | .image alt url => .image alt url
  | .math t txt => .math t txt
  | .footnote x xs => .footnote x (xs.map (addElanMetaInline name))
  | .link xs url => .link (xs.map (addElanMetaInline name)) url
  | .code s => .code s
  | .linebreak str => .linebreak str
  | .text str => .text str

private partial def addElanMetaBlock (name : String) : Doc.Block Verso.Genre.Manual → Doc.Block Verso.Genre.Manual
  | .para xs => .para (xs.map (addElanMetaInline name))
  | .other b xs => .other b (xs.map (addElanMetaBlock name))
  | .concat xs => .concat (xs.map (addElanMetaBlock name))
  | .blockquote xs => .blockquote (xs.map (addElanMetaBlock name))
  | .code s => .code s
  | .dl items => .dl (items.map fun ⟨xs, ys⟩ => ⟨xs.map (addElanMetaInline name), ys.map (addElanMetaBlock name)⟩)
  | .ul items => .ul (items.map fun ⟨ys⟩ => ⟨ys.map (addElanMetaBlock name)⟩)
  | .ol n items => .ol n (items.map fun ⟨ys⟩ => ⟨ys.map (addElanMetaBlock name)⟩)


@[directive_expander elan]
meta def elan : DirectiveExpander
  | args, contents => do
    let {name, spec, aliases} ← ElanCommandOptions.parse.run args
    let spec ←
      if spec.getString.trimAscii.isEmpty then
        pure []
      else
        match Parser.runParserCategory (← getEnv) `lake_cmd_spec spec.getString (← getFileName) with
        | .error e => throwErrorAt spec e
        | .ok stx =>
          match CommandSpec.ofSyntax stx with
          | .error e => throwErrorAt spec e
          | .ok spec => pure spec
    let nameStr := String.intercalate " " (name.map (·.toString (escape := false)))
    let contents ← contents.mapM fun b => do
      ``(addElanMetaBlock $(quote nameStr) $(← elabBlock b))
    pure #[← ``(Verso.Doc.Block.other (Block.elanCommand $(quote nameStr) $(quote <| aliases.map (·.toString (escape := false))) $(quote spec)) #[$contents,*])]

def elanCommandDomain : Name := `Manual.elanCommand

open Verso.Search in
private def elanCommandDomainMapper : DomainMapper := {
  displayName := "Elan Command",
  className := "elan-command-domain",
  dataToSearchables := "(domainData) =>
  Object.entries(domainData.contents).map(([key, value]) => ({
    searchKey: `elan ${key}`,
    address: `${value[0].address}#${value[0].id}`,
    domainId: 'Manual.elanCommand',
    ref: value,
  }))"
  : DomainMapper
}.setFont { family := .code }

open Verso.Genre.Manual.Markdown in
open Lean Elab Term Parser Tactic in
@[block_extension Block.elanCommand]
def elanCommand.descr : BlockDescr := withHighlighting {
  init st := st
    |>.setDomainTitle elanCommandDomain "Elan commands"
    |>.setDomainDescription elanCommandDomain "Detailed descriptions of Elan commands"
    |>.addQuickJumpMapper elanCommandDomain elanCommandDomainMapper

  traverse id info _ := do
    let Json.arr #[Json.str name, aliases, _] := info
      | reportError s!"Failed to deserialize data while traversing a Elan command, expected 3-element array starting with string but got {info}"
        pure none
    let aliases : List String ←
      match fromJson? (α := List String) aliases with
      | .ok v => pure v
      | .error e =>
        reportError s!"Failed to deserialize aliases while traversing a Elan command: {e}"; pure []
    let path ← (·.path) <$> read
    let _ ← Verso.Genre.Manual.externalTag id path name
    Index.addEntry id {term := Inline.concat #[.code name, .text " (Elan command)"]}
    modify fun st => st.saveDomainObject elanCommandDomain name id
    for a in aliases do
      modify fun st => st.saveDomainObject elanCommandDomain a id
    pure none

  toHtml := some <| fun _goI goB id info contents =>
    open Verso.Doc.Html in
    open Verso.Output in do
      let Json.arr #[ Json.str name, aliases, spec] := info
        | do reportError s!"Failed to deserialize data while making HTML for Elan command, got {info}"; pure .empty
      let .ok (aliases : List String) := FromJson.fromJson? aliases
        | do reportError s!"Failed to deserialize aliases while making HTML for Elan command, got {spec}"; pure .empty
      let .ok (spec : CommandSpec) := FromJson.fromJson? spec
        | do reportError s!"Failed to deserialize spec while making HTML for Elan command, got {spec}"; pure .empty

      let elanTok : Highlighted := .token ⟨.keyword none none none, "elan"⟩
      let nameTok : Highlighted := .token ⟨.keyword none none none, name⟩
      let spec : Highlighted := spec.toHighlighted

      let xref ← HtmlT.state
      let idAttr := xref.htmlId id

      let aliasHtml : Html :=
        match aliases with
        | [] => .empty
        | _::more => html%{
            <p>
              <strong>{if more.isEmpty then "Alias:" else "Aliases:"}</strong>
              {" "}
              {aliases.map (fun (a : String) => html%{<code>{s!"elan {a}"}</code>}) |>.intersperse (.text ", ")}
            </p>
          }

      return html%{
        <div class="namedocs" {...idAttr}>
          {← permalink id (inline := false)}
          <span class="label">Elan command</span>
          <pre class="signature hl lean block" data-lean-context={name.replace " "  "~~"}>
            {← (Highlighted.seq #[elanTok, .text " ", nameTok, .text " ", spec]).toHtml (g := Verso.Genre.Manual)}
          </pre>
          <div class="text">
            {aliasHtml}
            {← contents.mapM goB}
          </div>
        </div>
      }
  toTeX := none
  extraCss := [docstringStyle]

  localContentItem _ info _ := do
    if let Json.arr #[ Json.str name, _, _] := info then
      let str := s!"elan {name}"
      pure #[(str, html%{<code>{str}</code>})]
    else throw s!"Expected a three-element array with a string first, got {info}"
}

@[role_expander elanMeta]
meta def elanMeta : RoleExpander
  | args, inlines => do
    let () ← ArgParse.done.run args
    let #[arg] := inlines
      | throwError "Expected exactly one argument"
    let some { content := mName, .. } := CodeView.of arg
      | throwErrorAt arg "Expected code literal with the metavariable"
    let mName := mName.getVersoCode

    pure #[← `(show Verso.Doc.Inline Verso.Genre.Manual from .other {Manual.Inline.elanMeta with data := Json.arr #[$(quote mName), .null]} #[Inline.code $(quote mName)])]

@[inline_extension elanMeta]
def elanMeta.descr : InlineDescr := withHighlighting {
  traverse _ _ _ := do
    pure none
  toTeX :=
    some <| fun go _ _ content => do
      pure <| .seq <| ← content.mapM fun b => do
        pure <| .seq #[← go b, .raw "\n"]

  toHtml :=
    some <| fun _ _ data _ => do
      let (mName, ctx) :=
        match data with
        | .arr #[.str mName, .str cmdName] =>
          (mName, some cmdName)
        | .arr #[.str mName, _] =>
          (mName, none)
        | _ => ("", none)
      let hl : Highlighted := .token ⟨.var ⟨mName.toName⟩ mName none, mName⟩
      hl.inlineHtml ctx (g := Verso.Genre.Manual)
}


/--
Renders an Elan command line as code that links to the command's documentation.

The code is a subcommand name, optionally followed by arguments, such as `override set stable`. The
link target is the longest prefix of the code that is a documented subcommand.
-/
@[role_expander elan]
meta def elanInline : RoleExpander
  | args, inlines => do
    let () ← ArgParse.done.run args
    let #[arg] := inlines
      | throwError "Expected exactly one argument"
    let some { content := cmdName, .. } := CodeView.of arg
      | throwErrorAt arg "Expected code literal with the Elan command name"
    let name := cmdName.getVersoCode

    pure #[← `(show Verso.Doc.Inline Verso.Genre.Manual from .other {Manual.Inline.elan with data := $(quote name)} #[Inline.code $(quote name)])]

@[inline_extension elan]
def elan.descr : InlineDescr where
  traverse _ _ _ := do
    pure none
  toTeX :=
    some <| fun go _ _ content => do
      pure <| .seq <| ← content.mapM fun b => do
        pure <| .seq #[← go b, .raw "\n"]
  extraCss := [
r#"
a.elan-command {
  color: inherit;
  text-decoration: currentcolor underline dotted;
}
a.elan-command:hover {
  text-decoration: currentcolor underline solid;
}

"#
]
  toHtml :=
    some <| fun goI _ data is => do
      let (name) :=
        match data with
        | .str x => some x
        | _ => none

      if let some n := name then
        let words := n.splitOn " " |>.filter (!·.isEmpty)
        for len in (List.range words.length).reverse do
          let cmd := " ".intercalate (words.take (len + 1))
          if let some dest := (← read).traverseState.getDomainObject? elanCommandDomain cmd then
            for id in dest.ids do
              if let some dest := (← read).traverseState.externalTags[id]? then
                return html%{<a href={dest.link} class="elan-command"><code>{s!"elan {n}"}</code></a>}

      reportError s!"No name/dest for elan command {name}"
      is.mapM goI

@[role_expander elanArgs]
meta def elanArgs : RoleExpander
  | args, inlines => do
    let () ← ArgParse.done.run args
    let #[arg] := inlines
      | throwError "Expected exactly one argument"
    let some { content := spec, .. } := CodeView.of arg
      | throwErrorAt arg "Expected code literal with the Elan command name"

    match Parser.runParserCategory (← getEnv) `lake_cmd_spec spec.getVersoCode (← getFileName) with
    | .error e => throwErrorAt spec e
    | .ok stx =>
      match CommandSpec.ofSyntax stx with
      | .error e => throwErrorAt spec e
      | .ok spec =>
        let hl := spec.toHighlighted
        pure #[← ``(Verso.Doc.Inline.other (Inline.elanArgs $(quote hl)) #[])]

@[inline_extension elanArgs]
def elanArgs.descr : InlineDescr := withHighlighting {
  traverse _ _ _ := do
    pure none
  toTeX := none

  toHtml :=
    some <| fun _ _ data _ => do
      if let .arr #[hl, name] := data then
        match fromJson? (α := Highlighted) hl with
        | .error e => reportError s!"Couldn't deserialize Elan args: {e}"; return .empty
        | .ok hl =>
          let name := if let Json.str n := name then some n else none
          hl.inlineHtml name (g := Verso.Genre.Manual)
      else reportError s!"Expected two-element JSON array, got {data}"; return .empty
}
