import Lean

/-!
# LeanLint.Parse: Lean's own parser over a file, running none of the file's code

This is LeanLint's parser module (ADR 0003). It imports only `Lean` and no other `LeanLint`
module, and it holds no `partial`, `unsafe` or `opaque` declaration (the walkers use an explicit
stack), so another package can build a copy of this one file.

## What a pass runs

* `Lean.Parser.parseHeader`, then `Lean.Parser.parseCommand` until the terminal command.
* `importModules (loadExts := true)` of toolchain modules only (`importToolchain`): `Init` unless
  the header has `prelude`, every header import whose root is `Init`, `Std`, `Lean` or
  `LeanChecker` (`loadSet`), and every toolchain module that the file's project imports reach,
  which the caller reads from those modules' headers (`python/formal_core/leanlint.py`). Every
  other import is recorded and never loaded, so no project `.olean` is read and no project
  initializer runs. The caller runs `enableInitializersExecution` first, as every `lean` process
  does for the toolchain's own.
* `Lean.Elab.Command.elabCommandTopLevel` on the top-level command kinds in `Config.elaborate`, by
  default `scopeKinds ++ notationKinds`: `namespace`, `section`, `end`, `open`, `set_option`,
  `notation` and the mixfix commands. They change how later text parses, and their elaborators are
  the toolchain's. A notation's macro is compiled and never called by the pass, since it
  elaborates no use site; `codeFreeOptions` turns off asynchronous elaboration and the quotation
  precheck. Before it elaborates such a command, the pass scans the command's whole syntax for an
  attribute, an `elabTimeCode` node, an antiquotation and a Verso doc comment (`codeIn?`). On a
  hit it does not elaborate the command, which is then an effect. Lean runs the code a Verso doc's
  `{lean}` roles and `lean` code blocks hold when it adds the doc, and that code can stop Lean from
  adding the notation's parser (`versoDoc`). A plain Markdown doc runs no code, so the pass
  elaborates a notation or mixfix command with it, as Lean does. No other kind the pass elaborates
  by default has a doc comment.
* An `open` that names exactly one namespace, and whose elaboration fails only with "unknown
  namespace", keeps the scope it had before and is recorded as unresolved: such a namespace
  belongs to a project module, which is not loaded, or to the file's own declarations, which the
  pass does not elaborate. With the load set the caller gives, the pass has every toolchain module
  that Lean loads for a file whose project imports are in scope, so it resolves every toolchain
  namespace that Lean resolves.
* A namespace a project module declares can also redirect an `open` that does resolve. Inside
  `namespace MyNs`, Lean's `open Int` opens only `MyNs.Int` once that namespace exists
  (`resolveNamespace` takes the innermost match), so Int's scoped tokens stay off, while the pass
  opens the root `Int`. So in a file that imports a project module, an `open` inside a namespace
  that adds tokens is an effect, and so is an `… in …` whose `open` prefixes add tokens
  (`prefixTokens`) that the rest of the command uses. Lean's parser applies such a prefix while it
  reads the rest (`withOpen`), so that rest is not exact either; such an effect's text starts
  `Lean.Parser.Command.open before in`.
* A term or tactic `open … in` (`nestedOpenKinds`) inside a namespace that adds tokens makes its
  command an effect, whatever the file imports, since the file's own declarations can make the
  namespace too. Lean's parser applies it to the rest of the command (`withOpenDecl`), so that
  rest is not exact either; such an effect's text starts with the open's kind.

A pass never imports a project module, never elaborates a declaration, a Verso doc comment or any
other command (an `… in …` combinator included), and writes nothing.

## Effects

An *effect* is a command that could change the parser state when Lean runs it and that the pass
does not run (`effectOf`). Kinds are classified fail-closed: a command of an elaborated kind is not
an effect unless `codeIn?` finds something in it, in which case the pass does not elaborate it
either; a command of an `inertKinds` kind with no `@[` and no `elabTimeCode` node anywhere in it is
not an effect, nor is an `… in …` whose every prefix is an `open` or a `set_option` and whose last
part is inert by the same rule (its whole text is parsed before any of it runs). Everything else is
an effect: an unknown kind, an `in` holding a notation (its token outlives the section), a
`variable` whose binder runs `by_elab`, a notation whose right-hand side runs `by_elab` (Lean runs
that code at every use site) or whose doc comment is Verso (Lean runs that code when it adds the
doc), an `open` that a project namespace can redirect, and a term or tactic `open … in` that adds
tokens inside a namespace (above). Facts after a file's first effect hold only if that effect left
the parser state alone; the caller decides what may follow one.

What stays trusted: not every command that can register a token when Lean runs it is an effect.
When Lean elaborates an inert command, a notation's use site included, the term elaborators of the
toolchain and of the file's imports run on it; the pass runs none of them. A token one of them
registers is outside the facts, unless the code that registers it is written in the command, or in
the notation's right-hand side, as an `elabTimeCode` form. That list is a deny list. Code in a doc
comment is outside the facts too: under `doc.verso`, Lean runs it when it adds the doc to a
declaration, a notation or the module. The pass never elaborates a Verso doc. Lean undoes the
code's changes to the environment (`DocM.exec` and `DocM.execForModule` run under
`withoutModifyingEnv`, `Lean/Elab/DocString.lean`), but the code can throw, and then Lean stops
elaborating the command the doc is on. A notation or mixfix command would then lose its parser and
tokens, so one with a Verso doc is an effect. An inert command with a doc, a declaration or a
module doc, leaves the parser state alone whether or not its doc throws; that is trusted, as the
inert kinds are.

The pass elaborates no declaration, so a namespace the file's own declarations make is not in its
environment, and it can redirect an `open` as a project module's can. For a command-level `open`
or `open … in` prefix in a file that imports no project module, the pass relies on Lean's
`linter.ambiguousOpen`, and on the caller making that warning an error and refusing the options
that turn it off. The linter runs only on an `open` that Lean elaborates (`elabOpenDecl`,
`Lean/Elab/Open.lean`). Lean elaborates every command-level one, but a term or tactic `open … in`
only where it elaborates that term or tactic: not in a `first` alternative it never tries, say,
while its parser still applies the open. That is why such an open is an effect whatever the file
imports (above).
The facts match Lean's parse only for a file Lean accepts: a notation whose elaboration fails in
Lean because of a declaration (a `(name := …)` that clashes with one in the file or its imports)
makes Lean reject the file, while the pass, which elaborates no declaration, still adds its token.
A pass models `lean FILE` with no command-line or lakefile option that changes parsing
(`doc.verso` among them); the caller keeps it so.

## A parse with no elaboration

`parseHeader`, then ``importToolchain #[`Init]`` and `parseFile { elaborate := [] }`: a parse with no
elaboration at all. A caller can then apply its own policy to the header's imports and `prelude`
flag, and to each command's syntax (with `kinds`, `atoms`, `idents`, `nodesOfKind`,
`declModifiers?` and `derivingClasses`), its position, and the parse errors.
-/

namespace LeanLint

open Lean

/-- Module roots a pass may load: the toolchain's own. -/
def toolchainRoots : List Name := [`Init, `Std, `Lean, `LeanChecker]

def isToolchain (m : Name) : Bool := toolchainRoots.contains m.getRoot

/-- Elaborated by default: they set the namespace, the open namespaces and the options that later
text is parsed under. -/
def scopeKinds : List SyntaxNodeKind :=
  [``Lean.Parser.Command.namespace, ``Lean.Parser.Command.section, ``Lean.Parser.Command.end,
   ``Lean.Parser.Command.open, ``Lean.Parser.Command.set_option]

/-- Elaborated by default: they add tokens and parsers that later text is parsed with. -/
def notationKinds : List SyntaxNodeKind :=
  [``Lean.Parser.Command.notation, ``Lean.Parser.Command.mixfix]

/-- Kinds that Lean elaborates without changing the parser state, unless they carry an attribute
or elaboration-time code (`effectOf`). -/
def inertKinds : List SyntaxNodeKind :=
  [``Lean.Parser.Command.declaration, ``Lean.Parser.Command.variable,
   ``Lean.Parser.Command.universe, ``Lean.Parser.Command.check, ``Lean.Parser.Command.print,
   ``Lean.Parser.Command.printAxioms, ``Lean.Parser.Command.moduleDoc, ``Lean.Parser.Command.eoi]

/-- What an `… in …` may put before an inert command: both end with the combinator's section. -/
def inPrefixKinds : List SyntaxNodeKind :=
  [``Lean.Parser.Command.open, ``Lean.Parser.Command.set_option]

/-- Term and tactic forms that run code with access to the environment while the command around
them elaborates (`Init/Notation.lean`, `Init/Tactics.lean`). A deny list: a form missing here would
make a command look inert. -/
def elabTimeCode : List SyntaxNodeKind := [``Lean.Parser.Tactic.runTac, ``Lean.byElab]

/-- The term and tactic `open … in`. Lean's parser opens their namespaces while it reads the rest
(`withOpenDecl`), but Lean elaborates such an open, and so runs `linter.ambiguousOpen` on it, only
where it elaborates that term or tactic. -/
def nestedOpenKinds : List SyntaxNodeKind := [``Lean.Parser.Term.open, ``Lean.Parser.Tactic.open]

/-- Options for the elaborated commands: synchronous, and no quotation precheck, which would
elaborate a notation's right-hand side. -/
def codeFreeOptions : Options :=
  (Lean.Elab.async.set Options.empty false).setBool `quotPrecheck false

/-! ## Walkers -/

/-- Every node and leaf of `stx` in preorder, with an explicit stack. A node whose kind is in
`skip` is returned but not entered. -/
def preorder (stx : Syntax) (skip : List SyntaxNodeKind := []) : Array Syntax := Id.run do
  let mut out : Array Syntax := #[]
  let mut stack : Array Syntax := #[stx]
  while !stack.isEmpty do
    let s := stack.back!
    stack := stack.pop
    out := out.push s
    if let .node _ k args := s then
      unless skip.contains k do
        for a in args.reverse do
          stack := stack.push a
  return out

/-- The kind of every node in `stx`. -/
def kinds (stx : Syntax) : Array SyntaxNodeKind :=
  (preorder stx).filterMap fun | .node _ k _ => some k | _ => none

/-- The atoms (keywords and symbols) in `stx`. -/
def atoms (stx : Syntax) : Array String :=
  (preorder stx).filterMap fun | .atom _ v => some v | _ => none

/-- The identifiers in `stx`. -/
def idents (stx : Syntax) : Array Name :=
  (preorder stx).filterMap fun | .ident _ _ n _ => some n | _ => none

/-- The nodes of kind `k` in `stx`, outer before inner. -/
def nodesOfKind (k : SyntaxNodeKind) (stx : Syntax) : Array Syntax :=
  (preorder stx).filter fun | .node _ k' _ => k' == k | _ => false

/-- The `import` nodes of a header. -/
def importNodes (header : Syntax) : Array Syntax :=
  nodesOfKind ``Lean.Parser.Module.import header

/-- One field per slot of a `declModifiers` node, in its order: doc comment, attributes,
visibility, `protected`, `meta` or `noncomputable`, `unsafe`, `partial` or `nonrec`. -/
structure DeclMods where
  doc? : Option Syntax
  /-- The `attrInstance` nodes. -/
  attributes : Array Syntax
  visibility? : Option String
  isProtected : Bool
  computeKind? : Option String
  isUnsafe : Bool
  recKind? : Option String

/-- The first atom of `stx`, if any. -/
def firstAtom? (stx : Syntax) : Option String := (atoms stx)[0]?

/-- The slots of a `declModifiers` node; `none` for any other syntax. -/
def declModifiers? (stx : Syntax) : Option DeclMods :=
  if stx.getKind != ``Lean.Parser.Command.declModifiers || stx.getNumArgs != 7 then none
  else some {
    doc? := if stx[0].isNone then none else some stx[0][0]
    attributes := nodesOfKind ``Lean.Parser.Term.attrInstance stx[1]
    visibility? := firstAtom? stx[2]
    isProtected := !stx[3].isNone
    computeKind? := firstAtom? stx[4]
    isUnsafe := !stx[5].isNone
    recKind? := firstAtom? stx[6] }

/-- An attribute's name: the identifier of a simple attribute, else its first atom. -/
def attrName (inst : Syntax) : String :=
  let attr := inst[1]
  if attr.getKind == ``Lean.Parser.Attr.simple then attr[0].getId.toString
  else (firstAtom? attr).getD attr.getKind.toString

/-- The classes `deriving` clauses in `stx` name. -/
def derivingClasses (stx : Syntax) : Array Name :=
  (nodesOfKind ``Lean.Parser.Command.derivingClass stx).filterMap fun c => (idents c)[0]?

/-! ## Header -/

structure Header where
  stx : Syntax
  isPrelude : Bool
  /-- The explicit imports in header order, each with its 1-based line. -/
  imports : Array (Name × Nat)
  state : Lean.Parser.ModuleParserState
  messages : MessageLog

def parseHeader (ictx : Lean.Parser.InputContext) : IO Header := do
  let (stx, st, msgs) ← Lean.Parser.parseHeader ictx
  let imports := (importNodes stx.raw).map fun imp =>
    (((idents imp)[0]?).getD .anonymous, (ictx.fileMap.toPosition (imp.getPos?.getD 0)).line)
  return { stx := stx.raw, isPrelude := (kinds stx.raw).contains ``Lean.Parser.Module.prelude,
           imports, state := st, messages := msgs }

/-- The toolchain modules this file's own header names: `Init` unless `prelude`, then the toolchain
imports in header order, each once. A pass loads these and the toolchain modules that the file's
project imports reach, which only their headers give; the caller adds those. -/
def loadSet (h : Header) : Array Name := Id.run do
  let mut out : Array Name := if h.isPrelude then #[] else #[`Init]
  for (m, _) in h.imports do
    if isToolchain m && !out.contains m then
      out := out.push m
  return out

/-- The environment of toolchain modules `mods`. The caller has run
`enableInitializersExecution`. -/
def importToolchain (mods : Array Name) : IO Environment := do
  for m in mods do
    unless isToolchain m do
      throw <| IO.userError s!"LeanLint loads toolchain modules only, not {m}"
  importModules (mods.map fun m => { module := m }) {} (loadExts := true)

/-! ## Commands -/

structure Config where
  elaborate : List SyntaxNodeKind := scopeKinds ++ notationKinds
  options : Options := codeFreeOptions

/-- A message with its 1-based line and 0-based column. -/
structure Diag where
  line : Nat
  col : Nat
  message : String

structure Cmd where
  stx : Syntax
  index : Nat
  pos : Position
  endPos : Position
  /-- The namespace the command is parsed in. -/
  currNamespace : Name
  elaborated : Bool
  unresolvedOpen : Array Name
  /-- Tokens the command added to the token table, sorted. -/
  newTokens : Array String
  effect? : Option String
  errors : Array Diag
  /-- Some token of the command carries a comment in its source info. -/
  comment : Bool

structure ParsedFile where
  header : Header
  cmds : Array Cmd
  headerErrors : Array Diag
  parseErrors : Array Diag
  elabErrors : Array Diag
  firstEffect? : Option Nat

/-- An `… in …` combinator's prefixes, outermost first, and its last part. Any other command has
no prefix and is its own last part. -/
def inParts (stx : Syntax) : Array Syntax × Syntax := Id.run do
  let mut pre : Array Syntax := #[]
  let mut cur := stx
  while cur.getKind == ``Lean.Parser.Command.«in» do
    pre := pre.push cur[0]
    cur := cur[2]
  return (pre, cur)

/-- Does `stx` hold a doc comment that Lean elaborates as Verso: a `versoCommentBody` node, which
is how Lean tells one (`isVersoDocComment`), or any doc comment while `doc.verso` is set in `opts`,
the options of the scope `stx` is parsed in? Adding such a doc runs the code its `{lean}` roles and
`lean` code blocks hold, and that code can throw. For a notation or mixfix command Lean adds the
doc to the parser's definition before its `term_parser` attribute (`addNonRecAux`,
`Lean/Elab/PreDefinition/Basic.lean`), so a throw leaves the parser and its tokens out. A Markdown
doc runs no code: `addMarkdownDocString` only checks its manual links. -/
def versoDoc (opts : Options) (stx : Syntax) : Bool :=
  (kinds stx).contains ``Lean.Parser.Command.versoCommentBody
    || (opts.getBool `doc.verso && (kinds stx).contains ``Lean.Parser.Command.docComment)

/-- What in a command of an elaborated kind could run code when Lean elaborates or uses it,
anywhere in its syntax: an attribute, an `elabTimeCode` node, an antiquotation (any of
`Syntax.isAnyAntiquot`'s forms), which a notation's macro would splice in at its use site, or a
Verso doc comment (`versoDoc`; `opts` are the options of the scope `stx` is parsed in). `none` when
there is nothing. -/
def codeIn? (opts : Options) (stx : Syntax) : Option String := Id.run do
  if (atoms stx).contains "@[" then
    return some "attribute"
  if let some c := (kinds stx).find? elabTimeCode.contains then
    return some s!"elaboration-time code {c}"
  if let some a := (preorder stx).find? (·.isAnyAntiquot) then
    return some s!"antiquotation {a.getKind}"
  if versoDoc opts stx then
    return some "Verso doc comment"
  return none

/-- Why `stx`, parsed in a scope with options `opts`, is an effect when a pass elaborates the kinds
`elaborated`, or `none`. A command of an elaborated kind is an effect when `codeIn?` finds
something, and the pass does not elaborate it: Lean would run that code when it adds the command's
doc or at each use site, and the pass runs neither. `parseFile` adds the `open` effects that a
project namespace can redirect, which need the pass's environment. -/
def effectOf (elaborated : List SyntaxNodeKind) (opts : Options) (stx : Syntax) :
    Option String := Id.run do
  if elaborated.contains stx.getKind then
    return (codeIn? opts stx).map (s!"{·} in {stx.getKind}")
  let (pre, last) := inParts stx
  for p in pre do
    unless inPrefixKinds.contains p.getKind do
      return some s!"{p.getKind} before in"
  let k := last.getKind
  let under := if pre.isEmpty then "" else " under in"
  unless inertKinds.contains k do
    return some s!"{k}{under}"
  if (atoms last).contains "@[" then
    return some s!"attribute in {k}{under}"
  if let some c := (kinds last).find? elabTimeCode.contains then
    return some s!"elaboration-time code {c} in {k}{under}"
  return none

def nonBlank (s : Substring.Raw) : Bool := s.toString.toList.any fun (c : Char) => !c.isWhitespace

def infoHasComment : SourceInfo → Bool
  | .original lead _ trail _ => nonBlank lead || nonBlank trail
  | _ => false

/-- Does some token of `stx` carry a comment in its source info? -/
def hasComment (stx : Syntax) : Bool :=
  (preorder stx).any fun
    | .atom info _ => infoHasComment info
    | .ident info .. => infoHasComment info
    | _ => false

/-- The token table of `env`. -/
def tokenSet (env : Environment) : Std.HashSet String :=
  (Lean.Parser.parserExtension.getState env).tokens.values.foldl (fun s t => s.insert t) {}

/-- The tokens that the `open`s in `pre` add, applied in order, while Lean's parser reads what they
scope, sorted: the `open` prefixes of an `… in …`, or a term or tactic `open … in` after the ones
around it. This is what `withOpen` and `withOpenDecl` do (`Lean/Parser/Extension.lean`): for
`open X …` and `open scoped X …` they resolve each name against `env`, the namespace `ns` and the
open declarations, then activate that namespace's scoped syntax; the other `open` forms change no
token. All three `open` kinds hold the `openDecl` second. `env`, `ns` and `openDecls` are the
pass's own, before the command. -/
def prefixTokens (env : Environment) (ns : Name) (openDecls : List OpenDecl) (pre : Array Syntax) :
    Array String := Id.run do
  let mut env' := env
  let mut decls := openDecls
  for p in pre do
    unless p.getKind == ``Lean.Parser.Command.open || nestedOpenKinds.contains p.getKind do continue
    let d := p[1]
    let (ids, simple) :=
      if d.getKind == ``Lean.Parser.Command.openSimple then (d[0].getArgs.map (·.getId), true)
      else if d.getKind == ``Lean.Parser.Command.openScoped then (d[1].getArgs.map (·.getId), false)
      else (#[], false)
    for id in ids do
      for n in ResolveName.resolveNamespace env' ns decls id do
        if simple then decls := OpenDecl.simple n [] :: decls
        env' := Lean.Parser.parserExtension.activateScoped env' n
  let before := tokenSet env
  return ((tokenSet env').toArray.filter (!before.contains ·)).qsort (· < ·)

/-- Each term or tactic `open … in` in `stx`, in preorder, with the ones around it: outermost first,
itself last. The ones around it are in force while Lean's parser reads its namespaces. -/
def nestedOpens (stx : Syntax) : Array (Array Syntax) := Id.run do
  let mut out : Array (Array Syntax) := #[]
  let mut stack : Array (Syntax × Array Syntax) := #[(stx, #[])]
  while !stack.isEmpty do
    let (s, around) := stack.back!
    stack := stack.pop
    if let .node _ k args := s then
      let around := if nestedOpenKinds.contains k then around.push s else around
      if nestedOpenKinds.contains k then
        out := out.push around
      for a in args.reverse do
        stack := stack.push (a, around)
  return out

/-- How many namespaces an `open` command names. -/
def openNamespaceCount (stx : Syntax) : Nat :=
  let d := stx[1]
  if d.getKind == ``Lean.Parser.Command.openSimple then d[0].getNumArgs
  else if d.getKind == ``Lean.Parser.Command.openScoped then d[1].getNumArgs
  else 1

def diagOf (m : Message) : IO Diag := do
  return { line := m.pos.line, col := m.pos.column, message := ← m.data.toString }

def errorsOf (log : MessageLog) : IO (Array Diag) := do
  let mut out : Array Diag := #[]
  for m in log.toList do
    if m.severity == .error then
      out := out.push (← diagOf m)
  return out

/-- The pass over one file whose header `h` is parsed, in `env` (`importToolchain (loadSet h)`).
Each file starts from `env` itself, so its facts do not depend on files parsed before it. -/
def parseFile (cfg : Config) (ictx : Lean.Parser.InputContext) (h : Header) (env : Environment) :
    IO ParsedFile := do
  let mut cmdState := Lean.Elab.Command.mkState env {} cfg.options
  let mut pstate := h.state
  let mut log : MessageLog := {}
  let mut cmds : Array Cmd := #[]
  let mut elabErrors : Array Diag := #[]
  -- A namespace a project module declares, which the pass does not load, can redirect an `open`
  -- inside a namespace (the module docstring). A command-level `open` adds tokens only when the
  -- pass runs it; an `open` prefix of an `… in …` adds them while the rest is parsed.
  let opensRun := cfg.elaborate.contains ``Lean.Parser.Command.open
  let importsProject := h.imports.any fun (m, _) => !isToolchain m
  repeat
    let scope := cmdState.scopes.head!
    let pmctx : Lean.Parser.ParserModuleContext :=
      { env := cmdState.env, options := scope.opts, currNamespace := scope.currNamespace,
        openDecls := scope.openDecls }
    let startPos := pstate.pos
    let (stx, ps', log') := Lean.Parser.parseCommand ictx pmctx pstate log
    pstate := ps'
    log := log'
    let pos := ictx.fileMap.toPosition (stx.getPos?.getD startPos)
    let endPos := ictx.fileMap.toPosition (stx.getTailPos?.getD startPos)
    let redirectable := opensRun && importsProject && !scope.currNamespace.isAnonymous
    -- An `open` prefix whose tokens the rest of the combinator uses: the parse of that rest
    -- already depends on how the prefix resolved.
    let pre := (inParts stx).1
    let used := if redirectable && pre.any (·.getKind == ``Lean.Parser.Command.open) then
        let added := prefixTokens cmdState.env scope.currNamespace scope.openDecls pre
        ((atoms stx).filter added.contains).toList.eraseDups.toArray.qsort (· < ·)
      else #[]
    let mut effect? := if used.isEmpty then effectOf cfg.elaborate scope.opts stx
      else some s!"{``Lean.Parser.Command.open} before in adds tokens the command uses \
        ({", ".intercalate used.toList}) inside namespace {scope.currNamespace}; a project \
        namespace can redirect it"
    -- A term or tactic `open … in` that adds tokens, whatever the file imports: Lean's parser
    -- applies it to the rest of the command, a namespace the pass does not see (a project
    -- module's, or one the file's own declarations make) can redirect it, and Lean's linter sees
    -- it only where Lean elaborates it, which an untried `first` alternative escapes.
    if effect?.isNone && !scope.currNamespace.isAnonymous then
      let base := prefixTokens cmdState.env scope.currNamespace scope.openDecls pre
      for around in nestedOpens stx do
        if effect?.isNone then
          let added := (prefixTokens cmdState.env scope.currNamespace scope.openDecls
            (pre ++ around)).filter (!base.contains ·)
          unless added.isEmpty do
            effect? := some s!"{around.back!.getKind} adds tokens ({", ".intercalate added.toList}) \
              inside namespace {scope.currNamespace}; a namespace the pass does not see can \
              redirect it"
    -- Fail closed: a command of an elaborated kind that holds code is an effect, never run.
    let doElab := cfg.elaborate.contains stx.getKind && effect?.isNone
    let mut errs : Array Diag := #[]
    let mut unresolved : Array Name := #[]
    let mut fresh : Array String := #[]
    if doElab then
      let before := tokenSet cmdState.env
      let cmdCtx : Lean.Elab.Command.Context :=
        { cmdPos := startPos, fileName := ictx.fileName, fileMap := ictx.fileMap, snap? := none,
          cancelTk? := none }
      match (← (Lean.Elab.Command.elabCommandTopLevel stx |>.run cmdCtx
          |>.run cmdState).toIO') with
      | .ok (_, s) =>
        for m in s.messages.reportedPlusUnreported do
          if m.severity == .error then
            errs := errs.push (← diagOf m)
        -- A project namespace is not loaded; the scope stays as it was.
        if stx.getKind == ``Lean.Parser.Command.open && !errs.isEmpty
            && openNamespaceCount stx == 1
            && errs.all (fun e => (e.message.splitOn "unknown namespace").length > 1) then
          unresolved := (idents stx[1])[0]?.toArray
          errs := #[]
        else
          cmdState := { s with messages := {} }
      | .error e =>
        errs := errs.push { line := pos.line, col := pos.column,
                            message := s!"internal: {← e.toMessageData.toString}" }
      let after := tokenSet cmdState.env
      fresh := (after.toArray.filter (!before.contains ·)).qsort (· < ·)
      if redirectable && stx.getKind == ``Lean.Parser.Command.open && !fresh.isEmpty then
        effect? := some s!"{stx.getKind} adds tokens inside namespace {scope.currNamespace}; a \
          project namespace can redirect it"
    elabErrors := elabErrors ++ errs
    cmds := cmds.push
      { stx, index := cmds.size, pos, endPos, currNamespace := scope.currNamespace,
        elaborated := doElab, unresolvedOpen := unresolved, newTokens := fresh,
        effect?, errors := errs, comment := hasComment stx }
    if Lean.Parser.isTerminalCommand stx then break
  return { header := h, cmds, headerErrors := ← errorsOf h.messages, parseErrors := ← errorsOf log,
           elabErrors, firstEffect? := cmds.findIdx? (·.effect?.isSome) }

end LeanLint
