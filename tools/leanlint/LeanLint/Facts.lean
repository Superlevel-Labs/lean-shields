import LeanLint.Parse

/-!
# LeanLint.Facts: what a pass saw, as JSON (schema `formal-leanlint-facts/1`)

One JSON object per file (`fileFacts`), written as one line with `Json.compress` (keys sorted).
Nothing in it depends on time. `python/formal_core/leanlint.py` holds the same key sets and checks
every line against them. Lines are 1-based, columns 0-based in characters, as in Lean's
`Position`; `text` is always the file's own source text.

Per file:
* `schema`, `githash` (`Lean.githash`), `file` (as given), `size` (UTF-8 bytes read);
* `prelude`; `imports`: `[{"module", "line"}]`, the explicit imports in header order (not the
  implicit `Init`); `load`: the toolchain modules the pass imported, the file's own and those its
  project imports reach;
* `header_errors`, `parse_errors`, `elab_errors`: `[{"line", "col", "message"}]`; an unresolved
  one-namespace `open` is not an error. A header that uses the module system (`module`, or an
  import marked `public`, `meta` or `all`) gets one header error per such keyword: no other key
  records them, so `leanlint-parse` and every fact rule fail on the file instead of reading it as
  a plain header;
* `commands`: `[Command]`; `first_effect`: the index of the first effect, or `null`;
* `registered_tokens`: the sorted union of the commands' `new_tokens`;
* `set_options`: `[{"name", "value", "line", "cmd", "form"}]`, every `set_option` node; `form` is
  `command`, `in` (inside an `… in …`) or `nested` (a term or tactic);
* `bindings`: `[Binding]`;
* `name_pairs`: `[{"a", "b", "line", "cmd"}]`, every parenthesized pair of two name literals;
* `markers`: `[{"marker", "name", "line", "cmd"}]`. `marker` is `axiom` or `opaque` (declaration
  kinds), `unsafe` or `partial` (a modifier, or an `unsafe` term), `implemented_by` or `extern`
  (attributes), `sorry`, `admit` or `native_decide` (atoms), `native_config` (`+native`, or
  `native := …`, in a term's or a tactic's configuration, or a structure instance; the identifier
  is read as a name, so `+«native»` counts), `kernel_hook` (an identifier with a
  component `ofReduceBool`, `ofReduceNat`, `reduceBool` or `reduceNat`), `elab_time_code` (a
  `run_tac` or `by_elab` node). `name` is the enclosing declaration's name as written, or `null`.

`Command`:
* `i`, `kind` (the full node kind), `line`, `col`, `end_line`, `end_col` (the end of its last
  token), `first_line` (the source from the command's start to the end of that line; for
  messages), `namespace` (the one it is parsed in; `""` for none);
* `elaborated`, `unresolved_open` (names), `new_tokens`, `effect` (`null`, or why it is one; an
  effect in an `open` prefix of an `… in …` starts `Lean.Parser.Command.open before in`, and the
  rest of that command was parsed under it), `comment` (some token carries a comment in its source
  info), `in_prefixes` (the prefix kinds of an `… in …`, outermost first);
* `decl`: `null`, or `Decl` for a declaration (the last part of an `… in …` included);
* `tokens`: `[[line, col, kind, text]]`, every token outside doc comments in source order (the
  first alternative of an ambiguous parse). `kind` is `atom`, `ident`, `str`, `interp` (a chunk of
  an interpolated string), `char`, `num`, `sci` or `name`.

`Decl`:
* `kind` (`definition`, `theorem`, `abbrev`, `instance`, `structure`, `class`, `inductive`,
  `classInductive`, `axiom`, `opaque`, `example`, or the node kind's last component), `name` (as
  written; `null` for an anonymous instance or an example), `full_name` (with the namespace);
* `doc`, `attributes` (names), `visibility` (`null`, `private`, `protected`, `public`, or both,
  as in `private protected`), `noncomputable`, `unsafe`, `partial`, `nonrec`;
* `header_text` (the source from the keyword to before the value, `where` or `|`,
  whitespace-normalized; for messages), `binders` (`[{"bracket", "line"}]`, `bracket` `""` for a
  bare name), `type_tokens` (`[[kind, text]]`, or `null`), `where`, `deriving` (class names),
  `struct_fields` (`[[field, value_text]]` when the value is a structure instance, else `null`).

`Binding`: `name`, `form` (`def`, `let`, `let_mut`, `have`, `let_arrow`, `reassign`, `pattern`;
function parameters are not bindings), `line`, `cmd`, `type_tokens`, `value_kind` (node kind),
`value` (`{"array": [Elem]}` for an array literal, else `null`). `Elem` is `{"name": n}` for a
name literal (without its backticks), `{"pair": [a, b]}` for a pair of name literals, or
`{"other": "<token texts joined by spaces>"}`. A pattern binds every identifier in it.
-/

-- Above the namespace: an `open` inside one, in a file that imports a project module, is a
-- LeanLint effect when it adds tokens (`LeanLint.Parse`), and this one adds Lean's.
open Lean

namespace LeanLint

def schema : String := "formal-leanlint-facts/1"

/-! ## Source text -/

def sliceOf (ictx : Lean.Parser.InputContext) (a b : String.Pos.Raw) : String :=
  ({ str := ictx.inputString, startPos := a, stopPos := b } : Substring.Raw).toString

/-- The source of `stx`, from its first token to the end of its last. -/
def srcOf (ictx : Lean.Parser.InputContext) (stx : Syntax) : String :=
  match stx.getPos?, stx.getTailPos? with
  | some a, some b => sliceOf ictx a b
  | _, _ => ""

def lineOf (ictx : Lean.Parser.InputContext) (stx : Syntax) : Nat :=
  (ictx.fileMap.toPosition (stx.getPos?.getD 0)).line

/-- `s` with every run of whitespace made one space, and none at either end. -/
def squash (s : String) : String := Id.run do
  let mut out : Array Char := #[]
  let mut gap := false
  for c in s.toList do
    if c.isWhitespace then
      gap := !out.isEmpty
    else
      if gap then
        out := out.push ' '
      gap := false
      out := out.push c
  return String.ofList out.toList

def dropTicks (s : String) : String := String.ofList (s.toList.dropWhile (· == '`'))

/-- The source from `pos` to the end of its line. -/
def restOfLine (ictx : Lean.Parser.InputContext) (pos : String.Pos.Raw) (line : Nat) : String :=
  let stop := ictx.fileMap.positions[line]?.getD ictx.inputString.rawEndPos
  let s := if stop.byteIdx < pos.byteIdx then "" else sliceOf ictx pos stop
  String.ofList (s.toList.reverse.dropWhile (· == '\n')).reverse

/-! ## Tokens -/

def literalKinds : List (SyntaxNodeKind × String) :=
  [(strLitKind, "str"), (interpolatedStrLitKind, "interp"), (charLitKind, "char"),
   (numLitKind, "num"), (scientificLitKind, "sci"), (nameLitKind, "name")]

def docKinds : List SyntaxNodeKind :=
  [``Lean.Parser.Command.docComment, ``Lean.Parser.Command.moduleDoc]

structure Tok where
  line : Nat
  col : Nat
  kind : String
  text : String

def tokOf (ictx : Lean.Parser.InputContext) (kind : String) : SourceInfo → Option Tok
  | .original _ pos _ endPos =>
    if pos == endPos then none
    else
      let p := ictx.fileMap.toPosition pos
      some { line := p.line, col := p.column, kind, text := sliceOf ictx pos endPos }
  | _ => none

/-- The tokens of `stx` outside doc comments, in source order. Of an ambiguous parse only the
first alternative is read, since every alternative covers the same text. -/
def tokens (ictx : Lean.Parser.InputContext) (stx : Syntax) : Array Tok := Id.run do
  let mut out : Array Tok := #[]
  let mut stack : Array Syntax := #[stx]
  while !stack.isEmpty do
    let s := stack.back!
    stack := stack.pop
    match s with
    | .atom info _ =>
      if let some t := tokOf ictx "atom" info then out := out.push t
    | .ident info .. =>
      if let some t := tokOf ictx "ident" info then out := out.push t
    | .node _ k args =>
      match (literalKinds.find? (·.1 == k)).map (·.2) with
      | some kind =>
        if let some (Syntax.atom info _) := args[0]? then
          if let some t := tokOf ictx kind info then out := out.push t
      | none =>
        unless docKinds.contains k do
          let kids := if k == choiceKind then args.extract 0 1 else args
          for a in kids.reverse do
            stack := stack.push a
    | .missing => pure ()
  return out

def tokJson (t : Tok) : Json :=
  Json.arr #[toJson t.line, toJson t.col, toJson t.kind, toJson t.text]

/-- `[[kind, text]]`: tokens without positions, for comparing a type with a fixed shape. -/
def shapeJson (ts : Array Tok) : Json :=
  Json.arr (ts.map fun t => Json.arr #[toJson t.kind, toJson t.text])

/-! ## Declarations -/

/-- A child of `stx` that satisfies `p`, looking into `optional` and `many` groups one level. -/
def childWhere? (stx : Syntax) (p : Syntax → Bool) : Option Syntax := Id.run do
  for a in stx.getArgs do
    if p a then return some a
    if a.getKind == nullKind then
      for b in a.getArgs do
        if p b then return some b
  return none

def ofKind (k : SyntaxNodeKind) (stx : Syntax) : Bool := stx.getKind == k

def valueKinds : List SyntaxNodeKind :=
  [``Lean.Parser.Command.declValSimple, ``Lean.Parser.Command.declValEqns,
   ``Lean.Parser.Command.whereStructInst, ``Lean.Parser.Command.contractDeclVal]

def sigKinds : List SyntaxNodeKind :=
  [``Lean.Parser.Command.declSig, ``Lean.Parser.Command.optDeclSig]

def bracketKinds : List SyntaxNodeKind :=
  [``Lean.Parser.Term.explicitBinder, ``Lean.Parser.Term.implicitBinder,
   ``Lean.Parser.Term.strictImplicitBinder, ``Lean.Parser.Term.instBinder]

def declKindName (d : Syntax) : String :=
  if d.getKind == ``Lean.Parser.Command.structure then
    if d[0].getKind == ``Lean.Parser.Command.classTk then "class" else "structure"
  else match d.getKind with
    | .str _ s => s
    | k => k.toString

/-- Where a declaration's header ends: at its value, or at the `:=`, `where` or `|` that starts
its fields or constructors. -/
def headerEnd? (d : Syntax) : Option String.Pos.Raw := Id.run do
  for a in d.getArgs do
    if valueKinds.contains a.getKind then return a.getPos?
    if let .atom _ v := a then
      if v == ":=" || v == "where" then return a.getPos?
    if a.getKind == nullKind then
      if let some b := a.getArgs[0]? then
        let f := (firstAtom? b).getD ""
        if valueKinds.contains b.getKind || f == ":=" || f == "where" || f == "|" then
          return a.getPos?
  return none

/-- The type term of a `declSig` or `optDeclSig`. -/
def sigType? (sig : Syntax) : Option Syntax :=
  let t := sig[1]
  let ts := if t.getKind == ``Lean.Parser.Term.typeSpec then t else t[0]
  if ts.getKind == ``Lean.Parser.Term.typeSpec then some ts[1] else none

/-- The term a declaration's `:=` gives, if its value is one. -/
def declBody? (d : Syntax) : Option Syntax :=
  (childWhere? d (ofKind ``Lean.Parser.Command.declValSimple)).map (·[1])

def declIdent? (d : Syntax) : Option Syntax :=
  (childWhere? d (ofKind ``Lean.Parser.Command.declId)).map (·[0])

/-- The fields of a structure instance, as `{ … }` or as a `where` value. -/
def structFields? (ictx : Lean.Parser.InputContext) (d : Syntax) : Option Json := do
  let fields ← match childWhere? d (ofKind ``Lean.Parser.Command.whereStructInst), declBody? d with
    | some w, _ => some w[1]
    | none, some b => if b.getKind == ``Lean.Parser.Term.structInst then some b[2] else none
    | none, none => none
  let items := fields[0].getSepArgs.filter (ofKind ``Lean.Parser.Term.structInstField)
  return Json.arr <| items.map fun f =>
    let field := squash (srcOf ictx f[0])
    let value := match (nodesOfKind ``Lean.Parser.Term.structInstFieldDef f)[0]? with
      | some v => squash (srcOf ictx v[2])
      | none => if f[1].isNone then field else squash (srcOf ictx f[1])
    Json.arr #[toJson field, toJson value]

def declJson (ictx : Lean.Parser.InputContext) (ns : Name) (cmd : Syntax) : Json := Id.run do
  let mods := (declModifiers? cmd[0]).getD
    { doc? := none, attributes := #[], visibility? := none, isProtected := false,
      computeKind? := none, isUnsafe := false, recKind? := none }
  let d := cmd[1]
  let id? := declIdent? d
  let fullName := id?.map fun i =>
    let n := i.getId
    if n.getRoot == `_root_ then (n.replacePrefix `_root_ .anonymous).toString else (ns ++ n).toString
  let visibility := match mods.visibility?, mods.isProtected with
    | some v, true => some s!"{v} protected"
    | some v, false => some v
    | none, true => some "protected"
    | none, false => none
  let sig? := childWhere? d fun a => sigKinds.contains a.getKind
  let binders := match sig? with
    | some sig => sig[0].getArgs.map fun b =>
      let bracket := if bracketKinds.contains b.getKind then
          let a := (firstAtom? b).getD ""
          if b.getKind == ``Lean.Parser.Term.strictImplicitBinder && a == "{" then "{{" else a
        else ""
      Json.mkObj [("bracket", toJson bracket), ("line", toJson (lineOf ictx b))]
    | none => #[]
  let headerStop := (headerEnd? d).orElse fun _ => d.getTailPos?
  let headerText := match d.getPos?, headerStop with
    | some a, some b => squash (sliceOf ictx a b)
    | _, _ => ""
  return Json.mkObj [
    ("kind", toJson (declKindName d)),
    ("name", toJson (id?.map (srcOf ictx ·))),
    ("full_name", toJson fullName),
    ("doc", toJson mods.doc?.isSome),
    ("attributes", toJson (mods.attributes.map attrName)),
    ("visibility", toJson visibility),
    ("noncomputable", toJson (mods.computeKind? == some "noncomputable")),
    ("unsafe", toJson mods.isUnsafe),
    ("partial", toJson (mods.recKind? == some "partial")),
    ("nonrec", toJson (mods.recKind? == some "nonrec")),
    ("header_text", toJson headerText),
    ("binders", Json.arr binders),
    ("type_tokens", match sig?.bind sigType? with
      | some t => shapeJson (tokens ictx t)
      | none => Json.null),
    ("where", toJson ((atoms d).contains "where")),
    ("deriving", toJson ((derivingClasses d).map toString)),
    ("struct_fields", (structFields? ictx d).getD Json.null)]

/-! ## Bindings, pairs, options, markers -/

/-- A name literal's name, without its backticks. -/
def nameLit? (ictx : Lean.Parser.InputContext) (t : Syntax) : Option String :=
  if t.getKind == ``Lean.Parser.Term.quotedName then some (dropTicks (srcOf ictx t))
  else if t.getKind == ``Lean.Parser.Term.doubleQuotedName then some (srcOf ictx t[2])
  else none

/-- A parenthesized pair of two name literals. -/
def pairOf? (ictx : Lean.Parser.InputContext) (t : Syntax) : Option (String × String) := do
  guard (t.getKind == ``Lean.Parser.Term.tuple && t[1].getNumArgs == 3)
  let rest := t[1][2].getSepArgs
  guard (rest.size == 1)
  return (← nameLit? ictx t[1][0], ← nameLit? ictx rest[0]!)

def elemJson (ictx : Lean.Parser.InputContext) (t : Syntax) : Json :=
  match nameLit? ictx t, pairOf? ictx t with
  | some n, _ => Json.mkObj [("name", toJson n)]
  | none, some (a, b) => Json.mkObj [("pair", toJson #[a, b])]
  | none, none => Json.mkObj [("other", toJson (" ".intercalate ((tokens ictx t).map (·.text)).toList))]

def arrayLitKind : SyntaxNodeKind := ``«term#[_,]»

def valueJson (ictx : Lean.Parser.InputContext) (v : Syntax) : Json :=
  if v.getKind == arrayLitKind then
    Json.mkObj [("array", Json.arr (v[1].getSepArgs.map (elemJson ictx)))]
  else Json.null

/-- The form a binding below `stx` takes, when `stx` is a binding construct. -/
def constructForm? (stx : Syntax) : Option String :=
  let k := stx.getKind
  if [``Lean.Parser.Term.«let», ``Lean.Parser.Term.letI, ``Lean.Parser.Term.let_fun,
      ``Lean.Parser.Term.let_delayed, ``Lean.Parser.Term.let_tmp, ``Lean.Parser.Term.letrec,
      ``Lean.Parser.Term.doLetRec].contains k then some "let"
  else if [``Lean.Parser.Term.«have», ``Lean.Parser.Term.haveI,
      ``Lean.Parser.Term.doHave].contains k then some "have"
  else if k == ``Lean.Parser.Term.doLet then some (if stx[1].isNone then "let" else "let_mut")
  else if k == ``Lean.Parser.Term.doLetArrow then some "let_arrow"
  else if k == ``Lean.Parser.Term.doReassign || k == ``Lean.Parser.Term.doReassignArrow then
    some "reassign"
  else if k == ``Lean.Parser.Term.whereDecls then some "def"
  else none

/-- The identifiers of a pattern, as written. -/
def patternNames (ictx : Lean.Parser.InputContext) (pat : Syntax) : Array String :=
  (preorder pat).filterMap fun s => if s.isIdent then some (srcOf ictx s) else none

def optTypeTokens (ictx : Lean.Parser.InputContext) (optType : Syntax) : Json :=
  let ts := if optType.getKind == ``Lean.Parser.Term.typeSpec then optType else optType[0]
  if ts.getKind == ``Lean.Parser.Term.typeSpec then shapeJson (tokens ictx ts[1]) else Json.null

def bindingJson (ictx : Lean.Parser.InputContext) (name form : String) (at_ : Syntax) (cmd : Nat)
    (ty : Json) (value : Syntax) : Json :=
  Json.mkObj [("name", toJson name), ("form", toJson form), ("line", toJson (lineOf ictx at_)),
    ("cmd", toJson cmd), ("type_tokens", ty), ("value_kind", toJson value.getKind.toString),
    ("value", valueJson ictx value)]

/-- A `do` element's term, when it is one. -/
def doTerm (e : Syntax) : Syntax :=
  if e.getKind == ``Lean.Parser.Term.doExpr then e[0] else e

/-- The bindings of one command (see the module docstring). -/
def bindingsOf (ictx : Lean.Parser.InputContext) (i : Nat) (cmd : Syntax) : Array Json := Id.run do
  let mut out : Array Json := #[]
  let (_, last) := inParts cmd
  if last.getKind == ``Lean.Parser.Command.declaration then
    let d := last[1]
    if let (some id, some body) := (declIdent? d, declBody? d) then
      let ty := match childWhere? d (fun a => sigKinds.contains a.getKind) |>.bind sigType? with
        | some t => shapeJson (tokens ictx t)
        | none => Json.null
      out := out.push (bindingJson ictx (srcOf ictx id) "def" id i ty body)
  let mut stack : Array (Syntax × String) := #[(cmd, "let")]
  while !stack.isEmpty do
    let (s, form0) := stack.back!
    stack := stack.pop
    let form := (constructForm? s).getD form0
    let k := s.getKind
    if k == ``Lean.Parser.Term.letIdDecl || k == ``Lean.Parser.Term.letIdDeclNoBinders then
      if s[0][0].isIdent then
        out := out.push (bindingJson ictx (srcOf ictx s[0][0]) form s i (optTypeTokens ictx s[2]) s[4])
    else if k == ``Lean.Parser.Term.letEqnsDecl then
      if s[0][0].isIdent then
        out := out.push (bindingJson ictx (srcOf ictx s[0][0]) form s i (optTypeTokens ictx s[2]) s[3])
    else if k == ``Lean.Parser.Term.letPatDecl then
      for n in patternNames ictx s[0] do
        out := out.push (bindingJson ictx n "pattern" s i (optTypeTokens ictx s[2]) s[4])
    else if k == ``Lean.Parser.Term.doIdDecl then
      out := out.push (bindingJson ictx (srcOf ictx s[0]) form s i (optTypeTokens ictx s[1]) (doTerm s[3]))
    else if k == ``Lean.Parser.Term.doPatDecl then
      for n in patternNames ictx s[0] do
        out := out.push (bindingJson ictx n "pattern" s i (optTypeTokens ictx s[1]) (doTerm s[3]))
    else if k == ``Lean.Parser.Term.doLetElse then
      for n in patternNames ictx s[3] do
        out := out.push (bindingJson ictx n "pattern" s i Json.null s[5])
    if let .node _ _ args := s then
      for a in args.reverse do
        stack := stack.push (a, form)
  return out

def namePairsOf (ictx : Lean.Parser.InputContext) (i : Nat) (cmd : Syntax) : Array Json :=
  (nodesOfKind ``Lean.Parser.Term.tuple cmd).filterMap fun t => (pairOf? ictx t).map fun (a, b) =>
    Json.mkObj [("a", toJson a), ("b", toJson b), ("line", toJson (lineOf ictx t)), ("cmd", toJson i)]

def setOptionsOf (ictx : Lean.Parser.InputContext) (i : Nat) (cmd : Syntax) : Array Json := Id.run do
  let mut out : Array Json := #[]
  let all := preorder cmd
  for j in [0:all.size] do
    let s := all[j]!
    let k := s.getKind
    let form? :=
      if k == ``Lean.Parser.Command.set_option then some (if j == 0 then "command" else "in")
      else if k == ``Lean.Parser.Term.set_option || k == ``Lean.Parser.Tactic.set_option then
        some "nested"
      else none
    if let some form := form? then
      -- `set_option` ident (`.` ident)? value …: the name may end in a partial trailing dot.
      out := out.push (Json.mkObj [("name", toJson (srcOf ictx s[1] ++ srcOf ictx s[2])),
        ("value", toJson (srcOf ictx s[3])),
        ("line", toJson (lineOf ictx s)), ("cmd", toJson i), ("form", toJson form)])
  return out

def markerAtoms : List String := ["sorry", "admit", "native_decide"]

def kernelHooks : List String := ["ofReduceBool", "ofReduceNat", "reduceBool", "reduceNat"]

-- A term's configuration items, and a tactic's: `decide +native` is a tactic `optConfig`, whose
-- items are the Tactic kinds, not the Term ones.
def configKinds : List SyntaxNodeKind :=
  [``Lean.Parser.Term.posConfigItem, ``Lean.Parser.Term.valConfigItem,
   ``Lean.Parser.Tactic.posConfigItem, ``Lean.Parser.Tactic.valConfigItem]

def markersOf (ictx : Lean.Parser.InputContext) (i : Nat) (cmd : Syntax) : Array Json := Id.run do
  let (_, last) := inParts cmd
  let isDecl := last.getKind == ``Lean.Parser.Command.declaration
  let name : Json := if isDecl then toJson ((declIdent? last[1]).map (srcOf ictx ·)) else Json.null
  let mk (marker : String) (at_ : Syntax) : Json :=
    Json.mkObj [("marker", toJson marker), ("name", name), ("line", toJson (lineOf ictx at_)),
      ("cmd", toJson i)]
  let mut out : Array Json := #[]
  if isDecl then
    let kind := declKindName last[1]
    if kind == "axiom" || kind == "opaque" then
      out := out.push (mk kind last[1])
  for s in preorder cmd do
    match s with
    | .atom _ v =>
      if markerAtoms.contains v then out := out.push (mk v s)
    | .ident _ _ n _ =>
      if n.components.any fun c => kernelHooks.contains c.toString then
        out := out.push (mk "kernel_hook" s)
    | .node _ k _ =>
      if let some m := declModifiers? s then
        if m.isUnsafe then out := out.push (mk "unsafe" s[5])
        if m.recKind? == some "partial" then out := out.push (mk "partial" s[6])
      else if k == ``Lean.Parser.Term.attrInstance then
        let a := attrName s
        if a == "implemented_by" || a == "extern" then out := out.push (mk a s)
      else if k == ``Lean.Parser.Term.«unsafe» then
        out := out.push (mk "unsafe" s)
      else if configKinds.contains k then
        if (idents s)[0]? == some `native then out := out.push (mk "native_config" s)
      else if k == ``Lean.Parser.Term.structInstField then
        if s[0][0].isIdent && s[0][0].getId == `native then out := out.push (mk "native_config" s)
      else if elabTimeCode.contains k then
        out := out.push (mk "elab_time_code" s)
    | .missing => pure ()
  return out

/-! ## The file -/

/-- The header's module-system keywords, as header errors (module docstring). -/
def moduleSystemErrors (ictx : Lean.Parser.InputContext) (header : Syntax) : Array Diag :=
  let ks : List SyntaxNodeKind := [``Lean.Parser.Module.moduleTk, ``Lean.Parser.Module.«public»,
    ``Lean.Parser.Module.«meta», ``Lean.Parser.Module.«all»]
  (preorder header).filterMap fun n =>
    if ks.contains n.getKind then
      let p := ictx.fileMap.toPosition (n.getPos?.getD 0)
      some { line := p.line, col := p.column,
             message := s!"the module system is outside LeanLint's facts: `{(firstAtom? n).getD ""}`" }
    else none

def diagJson (d : Diag) : Json :=
  Json.mkObj [("line", toJson d.line), ("col", toJson d.col), ("message", toJson d.message)]

def nsString (n : Name) : String := if n.isAnonymous then "" else n.toString

def cmdJson (ictx : Lean.Parser.InputContext) (c : Cmd) : Json :=
  let (pre, last) := inParts c.stx
  let start := c.stx.getPos?.getD (ictx.fileMap.ofPosition c.pos)
  Json.mkObj [
    ("i", toJson c.index), ("kind", toJson c.stx.getKind.toString),
    ("line", toJson c.pos.line), ("col", toJson c.pos.column),
    ("end_line", toJson c.endPos.line), ("end_col", toJson c.endPos.column),
    ("first_line", toJson (restOfLine ictx start c.pos.line)),
    ("namespace", toJson (nsString c.currNamespace)),
    ("elaborated", toJson c.elaborated),
    ("unresolved_open", toJson (c.unresolvedOpen.map toString)),
    ("new_tokens", toJson c.newTokens),
    ("effect", toJson c.effect?),
    ("comment", toJson c.comment),
    ("in_prefixes", toJson (pre.map (·.getKind.toString))),
    ("decl", if last.getKind == ``Lean.Parser.Command.declaration then
        declJson ictx c.currNamespace last else Json.null),
    ("tokens", Json.arr ((tokens ictx c.stx).map tokJson))]

/-- The facts line of one file: `size` is the number of UTF-8 bytes read, `load` the modules the
pass imported. -/
def fileFacts (file : String) (size : Nat) (load : Array Name) (ictx : Lean.Parser.InputContext)
    (p : ParsedFile) : Json := Id.run do
  let mut setOptions : Array Json := #[]
  let mut bindings : Array Json := #[]
  let mut pairs : Array Json := #[]
  let mut markers : Array Json := #[]
  let mut registered : Array String := #[]
  for c in p.cmds do
    setOptions := setOptions ++ setOptionsOf ictx c.index c.stx
    bindings := bindings ++ bindingsOf ictx c.index c.stx
    pairs := pairs ++ namePairsOf ictx c.index c.stx
    markers := markers ++ markersOf ictx c.index c.stx
    for t in c.newTokens do
      unless registered.contains t do
        registered := registered.push t
  return Json.mkObj [
    ("schema", toJson schema), ("githash", toJson Lean.githash), ("file", toJson file),
    ("size", toJson size), ("prelude", toJson p.header.isPrelude),
    ("imports", Json.arr (p.header.imports.map fun (m, l) =>
      Json.mkObj [("module", toJson m.toString), ("line", toJson l)])),
    ("load", toJson (load.map toString)),
    ("header_errors", Json.arr ((p.headerErrors ++ moduleSystemErrors ictx p.header.stx).map diagJson)),
    ("parse_errors", Json.arr (p.parseErrors.map diagJson)),
    ("elab_errors", Json.arr (p.elabErrors.map diagJson)),
    ("commands", Json.arr (p.cmds.map (cmdJson ictx))),
    ("first_effect", toJson p.firstEffect?),
    ("registered_tokens", toJson (registered.qsort (· < ·))),
    ("set_options", Json.arr setOptions), ("bindings", Json.arr bindings),
    ("name_pairs", Json.arr pairs), ("markers", Json.arr markers)]

end LeanLint
