import Lean

/-!
# The decided certificates' elaborated terms (ADR 0006)

`lake env lean --run tools/CertTerms.lean MODULE NAMESPACE [MODULE NAMESPACE ...]`, after
`lake build`, loads each MODULE and prints what Lean elaborated for the decided certificate in
NAMESPACE: the type and value of `certificate` and of `nextStates`, the two generated constants the
headline names; the types of the three theorems, `certificate_checks`, the headline
`certificate_decided` and its corollary `certificate_states_safe`, which the headline's note in
docs/headlines.toml cites; and the axioms each of the five depends on. `tools/cert_to_lean.py
--check-terms` runs it on every entry of `formal_core.cert_lean.DECIDED_CERTIFICATES` and compares
its output with the forms `cert_lean.expected_terms` derives from the committed certificate.json
and the table.

`tools/cert_to_lean.py --check` pins the generated module's bytes. What those bytes elaborate to also
depends on the module's import closure: a `macro_rules` or `notation` there can rewrite a `nat_lit`
or a name before it is elaborated, rewrite a whole theorem, its statement or its proof, and a
declaration whose name has an inner `_root_` component (`FormalInstances._root_.Int.ofNat`)
captures a `_root_.`-anchored name written inside a namespace below that prefix. This file reads
the result instead. It imports only `Lean`, loads MODULE with `importModules` at run time, and
looks each constant up by a name it builds from a string, so it elaborates no syntax of MODULE's
closure and resolves no name: what it prints is the stored term.

The axioms are `Lean.collectAxioms`, the function `#print axioms` runs, run in `CoreM` on the
loaded environment. For an imported constant it reads the list Lean computed from the stored
constants when it wrote the module's `.olean`, which syntax cannot change. tools/AxiomReport.lean
lists the headline's axioms too, but it elaborates its own code with every library module's syntax
in scope, so a `macro_rules` in the closure can rewrite its soundness gate and the record it prints
(review, 2026-10-31). Here nothing of the closure is elaborated, so these axiom lines are the ones
to trust. Neither sees whether a proof is type-correct:
a closure macro can wrap a theorem in `set_option debug.skipKernelTC true`, and only the kernel
replay of CI's last lean-job step (`leanchecker`) checks the stored proofs again.

The printed form is defined here, with no pretty-printer and no options, so that it is canonical:
- a constant is its full name, then its universe levels as `.{l, ...}` when it has any. A name is
  its components joined by `.`: a string component that is a plain identifier as it is, any other
  string component quoted (`String.quote`), a numeric component as `!n`, and the empty name as
  `[anonymous]`. So a printed name starts with a letter, `_`, `"`, `!` or `[`;
- a raw `Nat` literal is its decimal digits, and a bound variable `#i`, its de Bruijn index;
- an application is `(f a ...)`: its spine, as `Expr.getAppFn` and `Expr.getAppArgs` collect it,
  in one pair of parentheses. They stop at an `mdata` or `let` node, so an application wrapped in
  one in head position prints as its own application in its own parentheses: `f a b` with `mdata`
  around `f a`, or with `f a` bound by a `let` whose body is the bound variable, prints
  `((f a) b)`, not `(f a b)` (a wrapped constant head prints as the constant). Either way an
  application's form is `(` and then its head's form, so it never starts with `(@`;
- every other node is `(@` and a word for its kind: `(@str "...")` for a raw `String` literal,
  `(@fun BI T B)` and `(@pi BI T B)` for binders, with BI one of `default`, `implicit`, `strict`
  or `inst`, `(@Sort l)`, `(@proj S i e)`, and `(@fvar n)` and `(@mvar n)`, which a closed constant
  never holds;
- a level is its number when it is a closed numeral, else `(succ l)`, `(max l l)`, `(imax l l)`, a
  parameter's name, or `(@mvar n)` for a metavariable.
No name starts with `@`, `#`, a digit or `(`, so a constant never prints like a literal, a bound
variable or another kind of node, and each kind's form is told apart by its first characters. Three
things are not printed, because they record how a term was written, not what it is: binder names,
metadata (`mdata`), and `let`s, whose bound values are substituted into their bodies before
printing (Lean's list-literal notation builds a long list through `let`s). So two terms print alike
only when they are equal up to binder names, metadata and `let` substitution, which the kernel
identifies too. The converse fails for an application wrapped in `mdata` or a `let` in head
position (above): such a term prints apart from the same term unwrapped. So the term check can
fail a term that is right, never pass one that is wrong. Lean's output for the committed modules
equals `cert_lean.expected_terms`, which writes every spine flat. `--printer-test` (below) checks
pairs of different terms that printed alike before the `(@` forms: a constant named `Sort`,
`proj`, `fun`, `pi`, `fvar`, `mvar`, `x.y` or `5` against the node or literal it imitated, and two
level metavariables.

Per pair it prints `CASE MODULE NAMESPACE`, then for each constant `CONST <name> <kind>` (`MISSING
<name>` if there is none), `TYPE <term>`, for the two definitions `VALUE <term>` (`VALUE -` for one
with no value), and `AXIOMS <names>`, sorted and comma-separated (`AXIOMS -` for none); then `END`.
It exits 2 on a bad argument list; `importModules` failing (an unbuilt or unknown module) exits
nonzero with Lean's message. `lake env lean --run tools/CertTerms.lean --printer-test` prints one
line per pair of `collisionPairs` and exits 1 if any two of a pair print alike; the self-test of
tools/cert_to_lean.py runs it.

What it does not see: what the constants the headline names are defined as (the instance module's
`spec`, `certS0` and deciders, and the legacy definitions they use), which review reads (ADR 0006,
Consequences); whether the stored proofs type-check (leanchecker, above); and code the closure
runs while Lean builds it (an `#eval`, an `elab`, or an `initialize` when Lean compiles a module
that imports it), which the CI threat model leaves to review. Its own `importModules` runs no
`initialize` of the closure (measured: a module whose initializer prints a line prints nothing
here).
-/

open Lean

namespace CertTerms

/-- A string component Lean would write without quotes: a letter or `_`, then letters, digits and
    `_ ' ! ?`, all ASCII. -/
def plainComponent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all fun c => c.isAlphanum || "_'!?".contains c

/-- A name, component by component (module docstring). -/
def nameStr : Name → String
  | .anonymous => "[anonymous]"
  | .str .anonymous s => component s
  | .str p s => nameStr p ++ "." ++ component s
  | .num .anonymous n => s!"!{n}"
  | .num p n => nameStr p ++ s!".!{n}"
where
  component (s : String) : String := if plainComponent s then s else s.quote

/-- A universe level (module docstring). -/
partial def levelStr (l : Level) : String :=
  match l.toNat with
  | some n => toString n
  | none =>
    match l with
    | .zero => "0"
    | .succ l => s!"(succ {levelStr l})"
    | .max a b => s!"(max {levelStr a} {levelStr b})"
    | .imax a b => s!"(imax {levelStr a} {levelStr b})"
    | .param n => nameStr n
    | .mvar id => s!"(@mvar {nameStr id.name})"

def binderStr : BinderInfo → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strict"
  | .instImplicit => "inst"

/-- `e`'s printed form appended to `acc` (module docstring): a constant as its name, and every node
    kind but an application, a `Nat` literal and a bound variable behind `(@`. -/
partial def exprStr (e : Expr) (acc : String) : String :=
  match e with
  | .bvar i => acc ++ s!"#{i}"
  | .fvar id => acc ++ s!"(@fvar {nameStr id.name})"
  | .mvar id => acc ++ s!"(@mvar {nameStr id.name})"
  | .sort l => acc ++ s!"(@Sort {levelStr l})"
  | .const n [] => acc ++ nameStr n
  | .const n ls => acc ++ nameStr n ++ ".{" ++ ", ".intercalate (ls.map levelStr) ++ "}"
  | .app .. =>
    let acc := exprStr e.getAppFn (acc ++ "(")
    e.getAppArgs.foldl (fun acc a => exprStr a (acc ++ " ")) acc ++ ")"
  | .lam _ t b bi => exprStr b (exprStr t (acc ++ s!"(@fun {binderStr bi} ") ++ " ") ++ ")"
  | .forallE _ t b bi => exprStr b (exprStr t (acc ++ s!"(@pi {binderStr bi} ") ++ " ") ++ ")"
  | .letE _ _ v b _ => exprStr (b.instantiate1 v) acc
  | .lit (.natVal n) => acc ++ toString n
  | .lit (.strVal s) => acc ++ s!"(@str {s.quote})"
  | .mdata _ e => exprStr e acc
  | .proj s i e => exprStr e (acc ++ s!"(@proj {nameStr s} {i} ") ++ ")"

def kindStr : ConstantInfo → String
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- A dotted name built from its string, component by component: no name resolution. -/
def dotted (s : String) : Name :=
  (s.splitOn ".").foldl Name.mkStr .anonymous

/-- The constants printed per case: the name below the namespace, and whether its value is printed
    (the two definitions; a theorem's proof is not compared, its axioms are). -/
def printed : List (String × Bool) :=
  [("certificate", true), ("nextStates", true),
   ("certificate_checks", false), ("certificate_decided", false), ("certificate_states_safe", false)]

/-- The axioms `n` depends on, by `Lean.collectAxioms` in `CoreM` on `env` (module docstring),
    printed and sorted. -/
def axiomsOf (env : Environment) (n : Name) : IO (Array String) := do
  let axs ← (collectAxioms n : CoreM (Array Name)).toIO' { fileName := "<CertTerms>", fileMap := default } { env }
  return (axs.map nameStr).qsort (· < ·)

def report (env : Environment) (ns : Name) : IO Unit := do
  for (short, withValue) in printed do
    let n := ns ++ dotted short
    match env.find? n with
    | none => IO.println s!"MISSING {nameStr n}"
    | some info =>
      let levels := if info.levelParams.isEmpty then "" else
        " .{" ++ ", ".intercalate (info.levelParams.map nameStr) ++ "}"
      IO.println s!"CONST {nameStr n} {kindStr info}{levels}"
      IO.println ("TYPE " ++ exprStr info.type "")
      if withValue then
        match info.value? with
        | some v => IO.println ("VALUE " ++ exprStr v "")
        | none => IO.println "VALUE -"
      let axs ← axiomsOf env n
      IO.println s!"AXIOMS {if axs.isEmpty then "-" else ",".intercalate axs.toList}"

/-- Pairs of different terms that printed alike before the `(@` forms (review, 2026-10-31), and a
    constant named like one of those forms. `--printer-test` requires each pair to print apart. -/
def collisionPairs : List (String × Expr × Expr) :=
  let c (s : String) : Expr := .const (Name.mkSimple s) []
  let lit (k : Nat) : Expr := .lit (.natVal k)
  let one : Level := .succ .zero
  [("Sort node / constant Sort applied to 1", .sort one, .app (c "Sort") (lit 1)),
   ("String literal / constant x.y", .lit (.strVal "x.y"), c "x.y"),
   ("String literal / constant 5", .lit (.strVal "5"), c "5"),
   ("projection / constant proj applied", .proj `S 0 (c "x"), mkAppN (c "proj") #[c "S", lit 0, c "x"]),
   ("lambda / constant fun applied", .lam `y (c "T") (.bvar 0) .default, mkAppN (c "fun") #[c "default", c "T", .bvar 0]),
   ("pi / constant pi applied", .forallE `y (c "T") (.bvar 0) .default, mkAppN (c "pi") #[c "default", c "T", .bvar 0]),
   ("free variable / constant fvar applied", .fvar ⟨`x⟩, .app (c "fvar") (c "x")),
   ("metavariable / constant mvar applied", .mvar ⟨`x⟩, .app (c "mvar") (c "x")),
   ("two level metavariables", .sort (.mvar ⟨`u⟩), .sort (.mvar ⟨`v⟩)),
   ("Sort node / constant @Sort applied to 1", .sort one, .app (c "@Sort") (lit 1))]

/-- `--printer-test`: one line per pair, then exit 0 only if every pair holds two different terms
    that print apart. -/
def printerTest : IO UInt32 := do
  let mut bad := 0
  for (label, a, b) in collisionPairs do
    let (pa, pb) := (exprStr a "", exprStr b "")
    if a == b then
      bad := bad + 1
      IO.println s!"EQUAL {label}: not two different terms"
    else if pa == pb then
      bad := bad + 1
      IO.println s!"ALIKE {label}: {pa}"
    else
      IO.println s!"APART {label}: {pa} | {pb}"
  if bad == 0 then
    IO.println s!"PRINTER-TEST PASSED: {collisionPairs.length} pairs of different terms print apart"
    return 0
  IO.println s!"PRINTER-TEST FAILED: {bad} of {collisionPairs.length} pairs do not print apart"
  return 1

def pairs : List String → Option (List (String × String))
  | [] => some []
  | m :: ns :: rest => ((m, ns) :: ·) <$> pairs rest
  | [_] => none

end CertTerms

open CertTerms in
def main (args : List String) : IO UInt32 := do
  if args == ["--printer-test"] then
    return ← printerTest
  let some ps := pairs args | do
    IO.eprintln "usage: lake env lean --run tools/CertTerms.lean MODULE NAMESPACE [MODULE NAMESPACE ...] | --printer-test"
    return 2
  if ps.isEmpty then
    IO.eprintln "usage: lake env lean --run tools/CertTerms.lean MODULE NAMESPACE [MODULE NAMESPACE ...] | --printer-test"
    return 2
  initSearchPath (← findSysroot)
  for (m, ns) in ps do
    let env ← importModules #[{ module := dotted m }] {}
    IO.println s!"CASE {m} {ns}"
    report env (dotted ns)
    IO.println "END"
  return 0
