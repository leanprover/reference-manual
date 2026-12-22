/-
Copyright (c) 2024 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: David Thrane Christiansen
-/

module
public import Verso.Doc.ArgParse

public import Lean.Elab.GuardMsgs
public meta import Manual.Meta.Basic
public meta import SubVerso.Examples.Messages.NormalizeMetavars
public meta import Verso.Doc.Elab.Block
public meta import Verso.Doc.Suggestion.Basic
public import VersoManual.Basic
public meta import VersoStem.InlineLean.Scopes
public meta import VersoManual.Compat
import VersoStem.HighlightedCode
import VersoManual.Compat
public meta import VersoStem.InlineLean
public meta import VersoManual.Basic

public section

namespace Manual


open Verso ArgParse Doc Elab Genre.Manual Html Code Highlighted.WebAssets
open Lean Elab Term Tactic

open Verso.Genre.Manual.InlineLean (withInlineLeanInfoTree elabInlineLean)
open Verso.Genre.Manual.InlineLean.Scopes (runWithOpenDecls runWithVariables)
open SubVerso.Highlighting
open SubVerso.Examples.Messages
open Lean.Doc (CodeView VersoCode VersoCodeBlock)

structure TacticOutputConfig where
  «show» : Bool := true
  severity : Option MessageSeverity
  summarize : Bool
  whitespace : GuardMsgs.WhitespaceMode
  expandTraces : List Name

private meta partial def many (p : ArgParse m α) : ArgParse m (List α) :=
  (· :: ·) <$> p <*> many p <|> pure []

meta def TacticOutputConfig.parser [Monad m] [MonadInfoTree m] [MonadLiftT CoreM m] [MonadEnv m] [MonadError m] : ArgParse m TacticOutputConfig :=
  TacticOutputConfig.mk <$>
    .flag `show true <*>
    .named `severity .messageSeverity true <*>
    .flag `summarize false <*>
    ((·.getD .exact) <$> .named `whitespace .whitespaceMode true) <*>
    (many (.named `expandTrace .name false))


private def checkTacticExample (goal : Term) (proofPrefix : Syntax) (tactic : Syntax) (pre post : VersoCodeBlock) : TermElabM Unit := do
  let statement ← elabType goal
  let mv ← Meta.mkFreshExprMVar (some statement)
  let Expr.mvar mvarId := mv
    | throwError "Not an mvar!"
  -- `runTactic` is too specialized for this purpose - we need to capture the unsolved goals, not
  -- throw them as an exception. This code is adapted from `runTactic`.
  let remainingGoals ← withInfoHole mvarId <| Tactic.run mvarId do
    withoutTacticIncrementality true <|
    withTacticInfoContext proofPrefix do
      -- also put an info node on the `by` keyword specifically -- the token may be `canonical` and thus shown in the info
      -- view even though it is synthetic while a node like `tacticCode` never is (#1990)
      evalTactic proofPrefix
    synthesizeSyntheticMVars (postpone := .no)
  -- `runTactic` extraction done. Now prettyprint the proof state.
  let st1 := goalsToMessageData remainingGoals
  --logInfoAt proofPrefix st1
  let goodPre ← (← addMessageContext st1).toString
  if pre.getVersoCodeBlock != goodPre then
    logErrorAt pre m!"Mismatch. Expected {indentD goodPre}\n but got {indentD pre.getVersoCodeBlock}"
  -- Run the example
  let remainingGoals' ← Tactic.run mvarId do
    withoutTacticIncrementality true <|
    withTacticInfoContext tactic do
      set (Tactic.State.mk remainingGoals)
      evalTactic tactic
  let st2 := goalsToMessageData remainingGoals'
  --logInfoAt tactic st2
  let goodPost ← (← addMessageContext st2).toString
  if post.getVersoCodeBlock != goodPost then
    logErrorAt post m!"Mismatch. Expected {indentD goodPost}\n but got {indentD post.getVersoCodeBlock}"

open Lean.Elab.Tactic.GuardMsgs in
private meta def checkTacticExample'
    (goal : Expr) (proofPrefix : Syntax) (tactic : Syntax)
    (pre post : VersoCodeBlock)
    (output : Option (VersoCodeBlock × TacticOutputConfig)) :
    TermElabM
      (Array (Highlighted.Goal Highlighted) ×
        Array (Highlighted.Goal Highlighted) ×
        Highlighted ×
        MessageSeverity) := do
  let mv ← Meta.mkFreshExprMVar (some goal)
  let Expr.mvar mvarId := mv
    | throwError "Not an mvar!"
  -- `runTactic` is too specialized for this purpose - we need to capture the unsolved goals, not
  -- throw them as an exception. This code is adapted from `runTactic`.
  let ((remainingGoals, _setupMsgs), preTree) ← withInlineLeanInfoTree `leanInline (← getRef) do
    let initMsgs ← Core.getMessageLog
    try
      Core.resetMessageLog
      let remainingGoals ←
        withInfoHole mvarId <| Tactic.run mvarId <|
        withoutTacticIncrementality true <|
        withTacticInfoContext proofPrefix do
          -- also put an info node on the `by` keyword specifically -- the token may be `canonical` and thus shown in the info
          -- view even though it is synthetic while a node like `tacticCode` never is (#1990)
          evalTactic proofPrefix
      synthesizeSyntheticMVars (postpone := .no)
      let msgs ← Core.getMessageLog
      pure (remainingGoals, msgs)
    finally Core.setMessageLog initMsgs


  -- `runTactic` extraction done. Now prettyprint the proof state.
  let st1 := goalsToMessageData remainingGoals
  --logInfoAt proofPrefix st1
  let goodPre ← (← addMessageContext st1).toString
  if pre.getVersoCodeBlock.trimAscii != goodPre.trimAscii then
    Verso.Doc.Suggestion.saveSuggestion pre ((goodPre.take 30).copy ++ "…") (goodPre ++ "\n")
    logErrorAt pre m!"Mismatch. Expected {indentD goodPre}\n but got {indentD pre.getVersoCodeBlock}"

  let ci : ContextInfo := {
    env := ← getEnv, fileMap := ← getFileMap, ngen := ← getNGen,
    mctx := ← getMCtx, options := ← getOptions,
    currNamespace := ← getCurrNamespace, openDecls := ← getOpenDecls
  }
  let hlPre ← highlightProofState ci remainingGoals (PersistentArray.empty.push preTree)

  -- Run the example
  let ((remainingGoals', msgs), postTree) ← withInlineLeanInfoTree `leanInline (← getRef) do
    let initMsgs ← Core.getMessageLog
    try
      Core.resetMessageLog
      let remainingGoals' ← Tactic.run mvarId <|
        withoutTacticIncrementality true <|
        withTacticInfoContext tactic do
          set (Tactic.State.mk remainingGoals)
          evalTactic tactic
      let msgs ← Core.getMessageLog
      pure (remainingGoals', msgs)
    finally Core.setMessageLog initMsgs
  let st2 := goalsToMessageData remainingGoals'
  --logInfoAt tactic st2
  let goodPost ← (← addMessageContext st2).toString

  if post.getVersoCodeBlock.trimAscii != goodPost.trimAscii then
    Verso.Doc.Suggestion.saveSuggestion post ((goodPost.take 30).copy ++ "…") (goodPost ++ "\n")
    logErrorAt post m!"Mismatch. Expected {indentD goodPost}\n but got {indentD post.getVersoCodeBlock}"

  let ci : ContextInfo := { ci with
    mctx := ← getMCtx
  }
  let hlPost ← highlightProofState ci remainingGoals' (PersistentArray.empty.push postTree)

  -- TODO suppress proof state bubbles here, at least as an option - `Inline.lean` needs to take that as an argument
  let hlTac ← highlight tactic msgs.toArray (PersistentArray.empty.push postTree)
  let outSev ← id <| do -- This 'id' is needed so that `return` in the `do` goes here
    if let some (wantedOut, config) := output then
      let processed ← msgs.toArray.mapM fun msg => do
            let head := if msg.caption != "" then msg.caption ++ ":\n" else ""
            let txt := withNewline <| head ++ (← msg.data.toString)
            pure (msg.severity, txt)
      for (sev, txt) in processed do
        if mostlyEqual config.whitespace wantedOut.getVersoCodeBlock txt then
          if let some s := config.severity then
            if s != sev then
              throwErrorAt wantedOut s!"Expected severity {sevStr s}, but got {sevStr sev}"
          return sev
      for (_, m) in processed do
        Verso.Doc.Suggestion.saveSuggestion wantedOut ((m.take 30).copy ++ "…") m
      throwErrorAt wantedOut "Didn't match - expected one of: {indentD (toMessageData <| processed.map (·.2))}\nbut got:{indentD (toMessageData wantedOut.getVersoCodeBlock)}"
    else pure .information

  return (hlPre, hlPost, hlTac, outSev)
where
  withNewline (str : String) := if str == "" || str.back != '\n' then str ++ "\n" else str

  sevStr : MessageSeverity → String
    | .error => "error"
    | .information => "information"
    | .warning => "warning"

  mostlyEqual (ws : WhitespaceMode) (s1 s2 : String) : Bool :=
    ws.apply s1.trimAscii.copy == ws.apply s2.trimAscii.copy


open Command

structure TacticGoalConfig where
  «show» : Bool

meta def TacticGoalConfig.parse [Monad m] [MonadInfoTree m] [MonadLiftT CoreM m] [MonadEnv m] [MonadError m] : ArgParse m TacticGoalConfig :=
  TacticGoalConfig.mk <$> (.flag `show true)

/-- The goal of a `tacticExample`, as a term. -/
@[role_expander goal]
meta def goal : RoleExpander
  | _, _ => throwError "`goal` is used only inside `tacticExample`"

meta section

/-- The tactics that set up the proof state of a `tacticExample`. -/
@[code_block_expander setup]
def setup : CodeBlockExpander
  | _, _ => throwError "`setup` is used only inside `tacticExample`"

/-- The expected messages of the tactic step of a `tacticExample`. -/
@[code_block_expander tacticOutput]
def tacticOutput : CodeBlockExpander
  | _, _ => throwError "`tacticOutput` is used only inside `tacticExample`"

/-- The tactic step of a `tacticExample`. -/
@[code_block_expander tacticStep]
def tacticStep : CodeBlockExpander
  | _, _ => throwError "`tacticStep` is used only inside `tacticExample`"

/-- The tactic step of a `tacticExample`. -/
@[role_expander tacticStep]
def tacticStepInline : RoleExpander
  | _, _ => throwError "`tacticStep` is used only inside `tacticExample`"

end

def Block.proofState : Block where
  name := `Manual.proofState

structure ProofStateOptions where
  tag : Option String := none


meta def ProofStateOptions.parse [Monad m] [MonadInfoTree m] [MonadLiftT CoreM m] [MonadEnv m] [MonadError m] : ArgParse m ProofStateOptions :=
  ProofStateOptions.mk <$> .named `tag .string true


open Lean.Parser in
/--
Show a proof state in the text. The proof goal is expected as a documentation comment immediately
prior to tactics.
-/
@[code_block_expander proofState]
meta def proofState : CodeBlockExpander
  | args, str => do
    let opts ← ProofStateOptions.parse.run args
    let altStr ← parserInputString str
    let p :=
      node nullKind <|
      andthen ⟨{}, whitespace⟩ <|
      andthen termParser <|
      andthen ⟨{}, whitespace⟩ <|
      andthen ":=" <| andthen ⟨{}, whitespace⟩ <| andthen "by" <|
      andthen ⟨{}, whitespace⟩ <|
      andthen (andthen {fn := (fun _ => (·.pushSyntax (mkIdent `tacticSeq)))} (parserOfStack 0)) <|
      optional <|
        andthen  ⟨{}, whitespace⟩ <|
        Command.docComment
    match runParser (← getEnv) (← getOptions) p altStr (← getFileName) with
    | .error es =>
      for (pos, msg) in es do
        log (severity := .error) (mkErrorStringWithPos  "<setup>" pos msg)
      throwErrorAt str "Failed to parse config (expected goal term, followed by ':=', 'by', and tactics, with optional docstring)"
    | .ok stx =>
      let goalStx := stx[0]
      let tacticStx := stx[4]
      let desired :=
        match stx[5][0] with
        | .missing => none
        | other => some (⟨other⟩ : TSyntax `Lean.Parser.Command.docComment)
      -- The goal is elaborated in the document's Lean scope, but its metavariable is created outside
      -- that scope, so the proof state shows only the goal's own hypotheses.
      let (remainingGoals, infoTree) ← withInlineLeanInfoTree `proofState (← getRef) do
            let goalExpr ← runWithOpenDecls <| runWithVariables fun _ => Elab.Term.elabTerm goalStx none
            let mv ← Meta.mkFreshExprMVar (some goalExpr)
            let Expr.mvar mvarId := mv
              | throwError "Not an mvar!"
            Tactic.run mvarId <|
            withoutTacticIncrementality true <|
            withTacticInfoContext tacticStx do
              evalTactic tacticStx
      synthesizeSyntheticMVars (postpone := .no)
      let ci : ContextInfo := {
        env := ← getEnv, fileMap := ← getFileMap, ngen := ← getNGen,
        mctx := ← getMCtx, options := ← getOptions,
        currNamespace := ← getCurrNamespace, openDecls := ← getOpenDecls
      }
      let hlState ← highlightProofState ci remainingGoals (PersistentArray.empty.push infoTree)
      let st := goalsToMessageData remainingGoals
      --logInfoAt proofPrefix st1
      let stStr ← (← addMessageContext st).toString
      if let some s := desired then
        if normalizeMetavars stStr.trimAscii.copy != normalizeMetavars s.getDocString.trimAscii.copy then
          logErrorAt s m!"Expected: {indentD stStr}\n\nGot: {indentD s.getDocString}"
          Verso.Doc.Suggestion.saveSuggestion s ((stStr.take 30).copy ++ "…") ("/--\n" ++ stStr ++ "\n-/\n")
      pure #[← `(Block.other {Block.proofState with data := ToJson.toJson (α := Option String × Array (Highlighted.Goal Highlighted)) ($(quote opts.tag), $(quote hlState))} #[Block.code $(quote stStr)])]




def proofStateStyle := r#"
.hl.lean.tactic-view {
  white-space: collapse;
}
.hl.lean.tactic-view .tactic-state {
  display: block;
  left: 0;
  padding: 0;
  border: none;
}
.hl.lean.tactic-view .tactic-state .goal {
  margin-top: 1em;
  margin-bottom: 1em;
  display: block;
}
.hl.lean.tactic-view .tactic-state .goal:first-child {
  margin-top: 0.25em;
}
.hl.lean.tactic-view .tactic-state .goal:last-child {
  margin-bottom: 0.25em;
}


"#



@[block_extension Manual.proofState]
def proofState.descr : BlockDescr := withHighlighting {
  traverse id data content := do
    match FromJson.fromJson? data (α := Option String × Array (Highlighted.Goal Highlighted)) with
    | .error e => reportError s!"Error deserializing proof state info: {e}"; pure none
    | .ok (none, _) => pure none
    | .ok (some t, v) =>
      let path ← (·.path) <$> read
      let _tag ← Verso.Genre.Manual.externalTag id path t
      pure <| some <| Block.other {Block.proofState with id := some id, data := ToJson.toJson (α := (Option String × _)) (none, v)} content

  toTeX := none
  extraCss := [proofStateStyle]

  toHtml :=
    some <| fun _ _ id data _ => do
      match FromJson.fromJson? (α := Option Tag × Array (Highlighted.Goal Highlighted)) data with
      | .error err =>
        reportError <| "Couldn't deserialize proof state while rendering HTML: " ++ err
        pure .empty
      | .ok (_, goals) =>
        let xref ← HtmlT.state
        let idAttr := xref.htmlId id

        pure html%{
          <div class="hl lean tactic-view">
            <div class="tactic-state" {...idAttr}>
              {← if goals.isEmpty then
                  pure html%{All goals completed! 🐙}
                else
                  .seq <$> goals.mapIdxM fun i x => withCollapsedSubgoals (g := Verso.Genre.Manual) .never <| x.toHtml (·.toHtml) i}
            </div>
          </div>
        }
}

structure StateConfig where
  tag : Option String := none
  «show» : Bool := true

meta section

def StateConfig.parse [Monad m] [MonadInfoTree m] [MonadLiftT CoreM m] [MonadEnv m] [MonadError m] : ArgParse m StateConfig :=
  StateConfig.mk <$> .named `tag .string true <*> (.flag `show true)

/-- The proof state of a `tacticExample` before its tactic step. -/
@[code_block_expander pre]
def pre : CodeBlockExpander
  | _, _ => throwError "`pre` is used only inside `tacticExample`"

/-- The proof state of a `tacticExample` after its tactic step. -/
@[code_block_expander post]
def post : CodeBlockExpander
  | _, _ => throwError "`post` is used only inside `tacticExample`"

end

/-- What the pieces of a `tacticExample` show from the run of its tactic step. -/
structure TacticExampleResult where
  pre : Array (Highlighted.Goal Highlighted)
  post : Array (Highlighted.Goal Highlighted)
  tactic : Highlighted
  outputSeverity : MessageSeverity

namespace TacticExample

/-- What the pieces of a `tacticExample` give its tactic step. -/
meta structure State where
  goal : Option Expr := none
  setup : Option Syntax := none
  pre : Option VersoCodeBlock := none
  tactic : Option Syntax := none
  post : Option VersoCodeBlock := none
  output : Option (VersoCodeBlock × TacticOutputConfig) := none
deriving TypeName

/--
Selects the roles `goal`, before everything else, and `tacticStep`, and the code blocks
`setup`, `pre`, `post`, `tacticStep` and `tacticOutput`.
-/
meta def select : Incremental.ContentView → CallbackM (Option Nat)
  | .inline (.role v) => do
    match ← CallbackM.resolveConst? v.name with
    | some ``goal => return some 1
    | some ``tacticStep => return some 0
    | _ => return none
  | .block (.codeblock v) => do
    let some x := v.name? | return none
    let extracted := #[``setup, ``pre, ``post, ``tacticStep, ``tacticOutput]
    return if (← CallbackM.resolveConst? x).any extracted.contains then some 0 else none
  | _ => return none

open Lean.Parser in
/--
Parses the tactics `str`, which are `what` in the messages. A parse error is reported at
`blame`.
-/
meta def parseTactics [Verso.Literal k] (str : TSyntax k) (blame : Syntax) (what : String) :
    DocElabM Syntax := do
  let altStr ← parserInputString str
  let p := andthen ⟨{}, whitespace⟩ <|
    andthen {fn := (fun _ => (·.pushSyntax (mkIdent `tacticSeq)))} (parserOfStack 0)
  match runParser (← getEnv) (← getOptions) p altStr (← getFileName) with
  | .error es =>
    for (pos, msg) in es do
      log (severity := .error) (mkErrorStringWithPos  "<setup>" pos msg)
    throwErrorAt blame s!"Failed to parse {what}"
  | .ok stx => pure stx

/-- The term of the proof state `goals` with the tag `tag`, shown as `str`. -/
meta def proofStateTerm (tag : Option String) (goals : Term) (str : VersoCodeBlock) :
    DocElabM Term := do
  let data ← `(ToJson.toJson (α := Option String × Array (Highlighted.Goal Highlighted))
    ($(quote tag), $goals))
  `(Block.other {Block.proofState with data := $data} #[Block.code $(quote str.getVersoCodeBlock)])

/--
Records a piece of a `tacticExample` in the state and returns its term. The terms of the proof
states, the tactic step and the output refer to the result of the step, the first of
`results`.
-/
meta def elabExtracted (results : Array Ident) :
    Incremental.ContentView → StateT State DocElabM Term
  | .inline (.role v) => do
    let some result := (results[0]? : Option Ident)
      | throwError "A `tacticExample` has the step that runs its tactic"
    let #[arg] := v.content
      | throwError "Expected exactly one argument"
    let some { content := code, .. } := CodeView.of arg
      | throwErrorAt arg "Expected code literal with the example name"
    match ← realizeGlobalConstNoOverload v.name with
    | ``goal =>
      let config ← TacticGoalConfig.parse.run (← parseArgs v.args)
      let altStr ← parserInputString code
      match Parser.runParserCategory (← getEnv) `term altStr (← getFileName) with
      | .error e => throwErrorAt code e
      | .ok stx =>
        let ((newMsgs, goalExpr), tree) ← elabInlineLean `leanInline (← getRef) fun _ => do
          let initMsgs ← Core.getMessageLog
          try
            Core.resetMessageLog
            let goalExpr ← Elab.Term.elabTerm stx none
            pure (← Core.getMessageLog, goalExpr)
          finally
            Core.setMessageLog initMsgs
        if (← get).goal.isSome then throwError "Goal already specified"
        modify ({ · with goal := some goalExpr })
        for msg in newMsgs.toArray do
          logMessage msg
        let hls := (← highlight stx #[] (PersistentArray.empty.push tree))
        if config.show then
          -- Just emit a normal Lean node - no need to do anything special with the rendered result
          ``(Inline.other (Verso.Genre.Manual.InlineLean.Inline.lean $(quote hls))
              #[Inline.code $(quote code.getVersoCode)])
        else
          ``(Inline.concat #[])
    | ``tacticStep =>
      let () ← ArgParse.done.run (← parseArgs v.args)
      let stx ← parseTactics code arg "tactic step"
      if (← get).tactic.isSome then throwError "Tactic step already specified"
      modify ({ · with tactic := some stx })
      ``(Inline.other
          (Verso.Genre.Manual.InlineLean.Inline.lean (TacticExampleResult.tactic $result))
          #[Inline.code $(quote code.getVersoCode)])
    | _ => throwUnsupportedSyntax
  | .block (.codeblock v) => do
    let some result := (results[0]? : Option Ident)
      | throwError "A `tacticExample` has the step that runs its tactic"
    let some x := v.name? | throwUnsupportedSyntax
    let args ← parseArgs v.args
    let str := v.content
    match ← realizeGlobalConstNoOverload x with
    | ``setup =>
      let () ← ArgParse.done.run args
      let stx ← parseTactics str str "setup"
      if (← get).setup.isSome then throwError "Setup already specified"
      modify ({ · with setup := some stx })
      ``(Block.concat #[])
    | ``tacticStep =>
      let () ← ArgParse.done.run args
      let stx ← parseTactics str str "tactic step"
      if (← get).tactic.isSome then throwError "Tactic step already specified"
      modify ({ · with tactic := some stx })
      ``(Block.other (Verso.Genre.Manual.InlineLean.Block.lean (TacticExampleResult.tactic $result))
          #[Block.code $(quote str.getVersoCodeBlock)])
    | ``pre =>
      let opts ← StateConfig.parse.run args
      if (← get).pre.isSome then logErrorAt (← getRef) "Pre-state already specified"
      else modify ({ · with pre := some str })
      if opts.show then proofStateTerm opts.tag (← ``(TacticExampleResult.pre $result)) str
      else ``(Block.concat #[])
    | ``post =>
      let opts ← StateConfig.parse.run args
      if (← get).post.isSome then logErrorAt (← getRef) "Post-state already specified"
      else modify ({ · with post := some str })
      if opts.show then proofStateTerm opts.tag (← ``(TacticExampleResult.post $result)) str
      else ``(Block.concat #[])
    | ``tacticOutput =>
      let opts ← TacticOutputConfig.parser.run args
      if (← get).output.isSome then logErrorAt (← getRef) "Expected output already specified"
      else modify ({ · with output := some (str, opts) })
      if opts.show then
        let data ← `(ToJson.toJson
          (Highlighted.Message.ofSeverityString (TacticExampleResult.outputSeverity $result)
            $(quote str.getVersoCodeBlock), $(quote opts.summarize),
           ($(quote opts.expandTraces) : List Lean.Name)))
        `(Block.other {Verso.Genre.Manual.InlineLean.Block.leanOutput with data := $data}
          #[Block.code $(quote str.getVersoCodeBlock)])
      else ``(Block.concat #[])
    | _ => throwUnsupportedSyntax
  | _ => throwUnsupportedSyntax

/-- Runs the tactic step on the goal after the setup, and returns what the pieces show. -/
meta def run : StateT State DocElabM Term := do
  let { goal, setup, pre, tactic, post, output } ← get
  let some goal := goal | throwError "No goal specified"
  let some setup := setup | throwError "No setup specified"
  let some pre := pre | throwError "No pre-state specified"
  let some tactic := tactic | throwError "No tactic specified"
  let some post := post | throwError "No post-state specified"
  let (hlPre, hlPost, hlTactic, outputSeverity) ←
    checkTacticExample' goal setup tactic pre post output
  ``(TacticExampleResult.mk $(quote hlPre) $(quote hlPost) $(quote hlTactic)
      $(quote outputSeverity))

end TacticExample

/--
A tactic step with the proof states before and after it, which are checked. The roles `goal`
and `tacticStep` and the code blocks `setup`, `pre`, `post`,
`tacticStep` and `tacticOutput` inside it give the goal, the setup, the proof states,
the tactic step and its expected messages.
-/
@[directive_expander tacticExample]
meta def tacticExample : IncrementalDirectiveExpander
  | args, blocks => do
    ArgParse.done.run args
    return Incremental.extractThen blocks TacticExample.select {} TacticExample.elabExtracted
      (steps := #[{ run := TacticExample.run }])
      fun _ blocks =>
        return Incremental.elabChildrenThen blocks fun xs => ``(Verso.Doc.Block.concat $xs)
