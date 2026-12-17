import Lean

/-!
# What Lean stored for a variant: obligation types, axioms, and the normalized `cert` tree

`lake env lean --run tools/variants/VariantTerms.lean MODULE NAME TIER [MODULE NAME TIER ...]`,
after `lake build`, loads the named modules and prints, per item, what the built `.olean` holds:

* tier `E` or `P`: NAME is a variant's namespace (`FormalVariants.Gsai01.V001`) and MODULE its
  module. Printed: the types of the tier's obligations (`cert` and `cert_eq` for Tier E; `cert`,
  `fallback`, `spec` and `certified` for Tier P, and the value of `spec`); the axioms of every
  constant the module declares; the certificate `NAME.cert` as a normalized tree.
* tier `R`: NAME is the full name of a bare certificate (`FormalVariants.Gsai01.refCert`, a
  calibration rewrite). Printed: that constant's axioms and its normalized tree.
* tier `M`: NAME is the namespace of a Tier P variant's monitor module
  (`FormalVariants.Gsai01.V004Monitor`) and MODULE that module. Printed: the types of its four
  theorems (`explain_sound`, `log_checks`, `log_holds`, `log_states_safe`) and the axioms of every
  constant the module declares. No tree: a monitor module has no certificate of its own.

It follows `tools/CertTerms.lean` and copies `plainComponent`, `nameStr`, `levelStr`, `binderStr`,
`exprStr`, `dotted` and `axiomsOf` from it unchanged. Like that file it imports only `Lean`, loads
the modules with `importModules` at run time, and looks each constant up by a name built from a
string. So it elaborates no syntax of a variant's closure and resolves no name: what it prints is
the stored term, whatever notation or macro was in scope when the module was built. The axioms are
`Lean.collectAxioms`, the function `#print axioms` runs. It does not check that a stored proof
type-checks; the kernel replay (`leanchecker`, CI's last lean-job step) does.

## Output

Per item, in argument order:

    VARIANT <NAME> <TIER>
    TYPE <constant> <term>        the obligations' types (tiers E, P and M), in `exprStr`'s form
    VALUE <constant> <term>       the value of `spec` (tier P)
    AXIOMS <names>                sorted, comma-separated; `-` for none
    NODES <n>                     the number of nodes of the tree (not for tier M)
    TREE <json>                   the tree (not for tier M)
    END

A problem with an item is a line `ERROR <text>` in its place, and the tool then exits 1 after
printing every item: a missing constant, a certificate with no value, or a tree that still holds
a constant of a project module that could have been unfolded and was not (an axiom or an opaque
constant), a free variable or a metavariable. Exit 2 on a bad argument list.
Nothing printed depends on time, and two runs on the same build are byte-identical.

## The tree

The value of the certificate, normalized so that how it was written matters less than what it is:

1. every constant whose module is not under `Init`, `Std` or `Lean` is replaced by its value,
   repeatedly (a variant cannot shrink its tree by moving the body into a helper definition). A
   project's inductive type, constructor, recursor or theorem has nothing to unfold and stays as
   a constant (fusion-01's `ToraxState` and `ToraxActuator`; a proof inside a `Decidable` instance);
2. beta-redexes are reduced;
3. `let` values are substituted;
4. metadata is dropped;
5. a projection of a constructor application is replaced by the field, so `standardWorld.bMin`
   becomes the literal `100`.

It is then printed as nested JSON arrays. A node is `[label, child, ...]`:

* `["app", head, arg, ...]`: an application, one node whose children are the head and the
  arguments (the spine `Expr.getAppFn` and `Expr.getAppArgs` give);
* `["lam", type, body]` and `["pi", type, body]`: binders, without the binder's name or kind;
* `["const:<name>"]`: a constant, by `nameStr`, without universe levels;
* `["lit:<n>"]` a `Nat` literal, `["str:<quoted>"]` a `String` literal;
* `["bvar:<i>"]`: a bound variable, by de Bruijn index;
* `["proj:<S>.<i>", e]`: a projection that step 5 could not reduce;
* `["sort:<level>"]`: a sort.

Binder names are not printed, so renaming a variable changes nothing. This normalization is not
Lean's definitional equality: it unfolds no toolchain constant, reduces no recursor and does no
eta. Two certificates with the same tree are the same term up to the five steps; two with
different trees may still be equal, as a Tier E variant and the reference are.
-/

open Lean

namespace VariantTerms

/-! ## Copied from tools/CertTerms.lean -/

/-- A string component Lean would write without quotes: a letter or `_`, then letters, digits and
    `_ ' ! ?`, all ASCII. -/
def plainComponent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all fun c => c.isAlphanum || "_'!?".contains c

/-- A name, component by component. -/
def nameStr : Name → String
  | .anonymous => "[anonymous]"
  | .str .anonymous s => component s
  | .str p s => nameStr p ++ "." ++ component s
  | .num .anonymous n => s!"!{n}"
  | .num p n => nameStr p ++ s!".!{n}"
where
  component (s : String) : String := if plainComponent s then s else s.quote

/-- A universe level. -/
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

/-- `e`'s printed form appended to `acc` (tools/CertTerms.lean's docstring defines it): a constant
    as its name, and every node kind but an application, a `Nat` literal and a bound variable
    behind `(@`. -/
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

/-- A dotted name built from its string, component by component: no name resolution. -/
def dotted (s : String) : Name :=
  (s.splitOn ".").foldl Name.mkStr .anonymous

/-- The axioms `n` depends on, by `Lean.collectAxioms` in `CoreM` on `env`. -/
def axiomsOf (env : Environment) (n : Name) : IO (Array String) := do
  let axs ← (collectAxioms n : CoreM (Array Name)).toIO' { fileName := "<VariantTerms>", fileMap := default } { env }
  return (axs.map nameStr).qsort (· < ·)

/-! ## Normalization -/

/-- Module roots whose constants stay as they are: the toolchain's. -/
def toolchainRoots : List Name := [`Init, `Std, `Lean]

/-- Is `n` declared outside the toolchain? A constant with no module is counted as a project's. -/
def isProject (env : Environment) (n : Name) : Bool :=
  match (env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]? with
  | some m => !toolchainRoots.contains m.getRoot
  | none => true

/-- The value of a project constant at levels `ls`, if it has one to compute with: a definition.
    A theorem has none (`ConstantInfo.value?` gives a proof no value), nor has an inductive type. -/
def projectValue? (env : Environment) (n : Name) (ls : List Level) : Option Expr :=
  if isProject env n then
    (env.find? n).bind fun info => info.value?.map fun v => v.instantiateLevelParams info.levelParams ls
  else none

/-- `x.i` for a normalized `x`: the field, when `x` is a constructor applied to all its
    arguments; else the projection, unreduced. -/
def reduceProj (env : Environment) (s : Name) (i : Nat) (x : Expr) : Expr :=
  match x.getAppFn with
  | .const c _ =>
    match env.find? c with
    | some (.ctorInfo ci) =>
      let args := x.getAppArgs
      if args.size == ci.numParams + ci.numFields then args[ci.numParams + i]! else .proj s i x
    | _ => .proj s i x
  | _ => .proj s i x

/-- Steps 1 to 5 of the module docstring. -/
partial def norm (env : Environment) (e : Expr) : Expr :=
  match e with
  | .mdata _ b => norm env b
  | .letE _ _ v b _ => norm env (b.instantiate1 v)
  | .lam n t b bi => .lam n (norm env t) (norm env b) bi
  | .forallE n t b bi => .forallE n (norm env t) (norm env b) bi
  | .proj s i x => reduceProj env s i (norm env x)
  | .const n ls =>
    match projectValue? env n ls with
    | some v => norm env v
    | none => e
  | .app .. =>
    let args := e.getAppArgs
    match e.getAppFn with
    | .const n ls =>
      match projectValue? env n ls with
      | some v => norm env (mkAppN v args).headBeta
      | none => mkAppN (.const n ls) (args.map (norm env))
    | .lam n t b bi => norm env ((Expr.lam n t b bi).beta args)
    | .mdata _ b => norm env (mkAppN b args)
    | .letE _ _ v b _ => norm env (mkAppN (b.instantiate1 v) args)
    | .proj s i x =>
      let p := reduceProj env s i (norm env x)
      if p.isProj then mkAppN p (args.map (norm env)) else norm env (mkAppN p args)
    | f => mkAppN f (args.map (norm env))
  | _ => e

/-- A constant with nothing to unfold, by its nature: an inductive type, one of its constructors,
    its recursor, or a theorem. A project's may stay in a normalized tree, as a constant. The
    first three are data: fusion-01's state and actuator command are structures of its legacy
    module, so every fusion-01 certificate holds them. A theorem is a proof, which a certificate
    carries without computing with it: the proofs inside the `Decidable` instance of an equality
    of two structures, or of a proposition the legacy module defines. A certificate is a function
    to `Bool`, so no part of what it computes can be a theorem. gsai-01's states and actions are
    `Int`, and its trees hold none of the four. -/
def isData (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.inductInfo _) => true
  | some (.ctorInfo _) => true
  | some (.recInfo _) => true
  | some (.thmInfo _) => true
  | _ => false

/-- What a normalized tree must not hold: constants of project modules other than inductive types,
    constructors, recursors and theorems (so: an axiom or an opaque constant, which hides what it
    stands for), free variables and metavariables, each as a message, without duplicates, in
    first-seen order. -/
partial def leftovers (env : Environment) (e : Expr) (acc : Array String) : Array String :=
  let add (s : String) := if acc.contains s then acc else acc.push s
  match e with
  | .const n _ =>
    if isProject env n && !isData env n then add s!"the project constant {nameStr n}, which has no value to unfold" else acc
  | .fvar id => add s!"the free variable {nameStr id.name}"
  | .mvar id => add s!"the metavariable {nameStr id.name}"
  | .app f a => leftovers env a (leftovers env f acc)
  | .lam _ t b _ => leftovers env b (leftovers env t acc)
  | .forallE _ t b _ => leftovers env b (leftovers env t acc)
  | .letE _ t v b _ => leftovers env b (leftovers env v (leftovers env t acc))
  | .mdata _ b => leftovers env b acc
  | .proj _ _ x => leftovers env x acc
  | _ => acc

/-! ## The tree -/

def leaf (label : String) : Json := Json.arr #[Json.str label]

/-- The tree of a normalized term (module docstring). -/
partial def tree (e : Expr) : Json :=
  match e with
  | .bvar i => leaf s!"bvar:{i}"
  | .fvar id => leaf s!"fvar:{nameStr id.name}"
  | .mvar id => leaf s!"mvar:{nameStr id.name}"
  | .sort l => leaf s!"sort:{levelStr l}"
  | .const n _ => leaf s!"const:{nameStr n}"
  | .app .. => Json.arr (#[Json.str "app", tree e.getAppFn] ++ e.getAppArgs.map tree)
  | .lam _ t b _ => Json.arr #[Json.str "lam", tree t, tree b]
  | .forallE _ t b _ => Json.arr #[Json.str "pi", tree t, tree b]
  | .letE _ _ v b _ => tree (b.instantiate1 v)
  | .lit (.natVal n) => leaf s!"lit:{n}"
  | .lit (.strVal s) => leaf s!"str:{s.quote}"
  | .mdata _ b => tree b
  | .proj s i x => Json.arr #[Json.str s!"proj:{nameStr s}.{i}", tree x]

/-- The number of nodes of `tree e`. -/
partial def nodes (e : Expr) : Nat :=
  match e with
  | .app .. => e.getAppArgs.foldl (fun n a => n + nodes a) (1 + nodes e.getAppFn)
  | .lam _ t b _ => 1 + nodes t + nodes b
  | .forallE _ t b _ => 1 + nodes t + nodes b
  | .letE _ _ v b _ => nodes (b.instantiate1 v)
  | .mdata _ b => nodes b
  | .proj _ _ x => 1 + nodes x
  | _ => 1

/-! ## The report -/

/-- The obligations printed per tier: the name below the namespace, and whether its value is
    printed besides its type. -/
def obligations : String → List (String × Bool)
  | "E" => [("cert", false), ("cert_eq", false)]
  | "P" => [("cert", false), ("fallback", false), ("spec", true), ("certified", false)]
  | "M" => [("explain_sound", false), ("log_checks", false), ("log_holds", false), ("log_states_safe", false)]
  | _ => []

def tiers : List String := ["E", "P", "R", "M"]

/-- The constants the module `m` declares, as its `.olean` lists them. -/
def moduleConstants (env : Environment) (m : Name) : Option (Array Name) :=
  (env.getModuleIdx? m).bind fun idx => env.header.moduleData[idx.toNat]?.map (·.constNames)

/-- One item's lines. Returns whether it printed an `ERROR`. -/
def report (env : Environment) (module name tier : String) : IO Bool := do
  let mut bad := false
  IO.println s!"VARIANT {name} {tier}"
  let ns := dotted name
  for (short, withValue) in obligations tier do
    let n := ns ++ dotted short
    match env.find? n with
    | none =>
      bad := true
      IO.println s!"ERROR missing constant {nameStr n}"
    | some info =>
      IO.println (s!"TYPE {nameStr n} " ++ exprStr info.type "")
      if withValue then
        match info.value? with
        | some v => IO.println (s!"VALUE {nameStr n} " ++ exprStr v "")
        | none =>
          bad := true
          IO.println s!"ERROR {nameStr n} has no value"
  -- Axioms: of every constant the variant's module declares, or of the one bare certificate.
  let certName := if tier == "R" then ns else ns ++ `cert
  let consts ← if tier == "R" then pure #[certName] else
    match moduleConstants env (dotted module) with
    | some cs => pure cs
    | none => do
      bad := true
      IO.println s!"ERROR module {module} is not loaded"
      pure #[]
  let mut axs : Array String := #[]
  for c in consts do
    if env.contains c then
      for a in ← axiomsOf env c do
        unless axs.contains a do axs := axs.push a
  axs := axs.qsort (· < ·)
  IO.println s!"AXIOMS {if axs.isEmpty then "-" else ",".intercalate axs.toList}"
  if tier == "M" then
    IO.println "END"
    return bad
  match env.find? certName with
  | none =>
    bad := true
    IO.println s!"ERROR missing constant {nameStr certName}"
  | some info =>
    match info.value? with
    | none =>
      bad := true
      IO.println s!"ERROR {nameStr certName} has no value"
    | some v =>
      let t := norm env v
      let left := leftovers env t #[]
      if left.isEmpty then
        IO.println s!"NODES {nodes t}"
        IO.println ("TREE " ++ (tree t).compress)
      else
        bad := true
        for l in left do
          IO.println s!"ERROR the normalized tree of {nameStr certName} holds {l}"
  IO.println "END"
  return bad

def triples : List String → Option (List (String × String × String))
  | [] => some []
  | m :: n :: t :: rest => ((m, n, t) :: ·) <$> triples rest
  | _ => none

def usage : String :=
  "usage: lake env lean --run tools/variants/VariantTerms.lean MODULE NAME TIER [MODULE NAME TIER ...]" ++
    "   (TIER is E, P, R or M)"

end VariantTerms

open VariantTerms in
def main (args : List String) : IO UInt32 := do
  let some items := triples args | do
    IO.eprintln usage
    return 2
  if items.isEmpty || items.any (fun (_, _, t) => !tiers.contains t) then
    IO.eprintln usage
    return 2
  initSearchPath (← findSysroot)
  -- One environment for every module named: they are modules of one package.
  let mods := (items.map (·.1)).eraseDups
  let env ← importModules (mods.toArray.map fun m => { module := dotted m }) {}
  let mut bad := false
  for (m, n, t) in items do
    if ← report env m n t then
      bad := true
  return if bad then 1 else 0
