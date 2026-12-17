import FormalInstances.Gsai01Monitor
import FormalVariants.Gsai01.Base
import FormalVariants.Gsai01.Registry

/-!
# The run behind each Tier P variant's monitor artifact

`lake env lean --run tools/variants/MonitorExport.lean`, after `lake build`, runs the shield built
on each accepted Tier P variant (`FormalVariants.Gsai01.Registry.tierP`) once, and prints the log
of that run. `tools/variants/emit.py --monitors` writes the output to
`tools/variants/monitors/gsai01.jsonl` and renders one module per variant from it,
`FormalVariants/Gsai01/V<nnn>Monitor.lean`, whose theorem `log_checks` has the kernel check the
log by `decide`. So this tool is not trusted for what `log_checks` states: a line with a wrong gate
or executed column, or with a transition that no valid disturbance explains, gives a module that
does not build. That theorem does not say that the observed states are those of the disturbances
named below (an observed state changed to another that a valid disturbance explains still builds);
CI checks that by making this output again and comparing it with the committed file.

The run's inputs are not typed here. They are read from the reference's own explained log,
`FormalInstances.Gsai01Monitor.explainedLog`: its initial state, its ten proposals, and the ten
disturbances that produced its observations (recovered with `Gsai01Monitor.recover` from its
states and executed actions). Each variant is run from the same state on the same proposals and
disturbances; what differs is the gate. At each step the variant's `fallback` gives the row's
fallback, the variant's `cert` decides whether the proposal passes, and the reference's `step`
gives the next state.

Output, one JSON object per line, in a fixed order:

    {"inputs":{"case":"gsai-01","source":"FormalInstances.Gsai01Monitor.explainedLog","s0":200,"proposals":[...],"disturbances":[...]}}
    {"id":"reference","s0":200,"rows":[[proposal,fallback,next state],...],"passed":[...],"executed":[...]}
    {"id":"V004","s0":200,"rows":[...],"passed":[...],"executed":[...]}

The `reference` line is the reference's explained log itself, printed for comparison: a variant
whose line equals it gated this run exactly as the reference did.

The file holds no `#eval`. It is a tool, not a library module.
-/

namespace MonitorExport

open FormalVariants.Gsai01

/-- The reference log the inputs are read from. -/
def source : FormalCore.Shield.LogCertificate Int Int := FormalInstances.Gsai01Monitor.explainedLog

def proposals : List Int := source.rows.map fun row => row.1

/-- The disturbance behind each row of the reference log: the one that takes the row's state to
    its observed next state under the executed action. -/
def recovered : Int → List (Int × Int × Int) → List Int → List Int
  | s, (_, _, s') :: rows, a :: executed => FormalInstances.Gsai01Monitor.recover s a s' :: recovered s' rows executed
  | _, _, _ => []

def disturbances : List Int := recovered source.s0 source.rows source.executed

/-- One run of the gate built on `cert` and `fallback`: the rows, the gate column and the
    executed column. -/
def run (cert : Int → Int → Bool) (fallback : Int → Int) :
    Int → List Int → List Int → List (Int × Int × Int) × List Bool × List Int
  | s, u :: us, d :: ds =>
    let fb := fallback s
    let pass := cert s u
    let a := if pass then u else fb
    let s' := refSpec.step s a d
    let rest := run cert fallback s' us ds
    ((u, fb, s') :: rest.1, pass :: rest.2.1, a :: rest.2.2)
  | _, _, _ => ([], [], [])

def ints (xs : List Int) : String := "[" ++ ",".intercalate (xs.map toString) ++ "]"

def bools (bs : List Bool) : String := "[" ++ ",".intercalate (bs.map fun b => if b then "true" else "false") ++ "]"

def rowsJson (rows : List (Int × Int × Int)) : String :=
  "[" ++ ",".intercalate (rows.map fun row => ints [row.1, row.2.1, row.2.2]) ++ "]"

def inputsLine : String :=
  "{\"inputs\":{\"case\":\"gsai-01\",\"source\":\"FormalInstances.Gsai01Monitor.explainedLog\",\"s0\":" ++
    toString source.s0 ++ ",\"proposals\":" ++ ints proposals ++ ",\"disturbances\":" ++ ints disturbances ++ "}}"

/-- One log as a line. The ids are `reference` and the registry's `V<nnn>` strings, which need no
    JSON escaping. -/
def logLine (id : String) (rows : List (Int × Int × Int)) (passed : List Bool) (executed : List Int) : String :=
  "{\"id\":\"" ++ id ++ "\",\"s0\":" ++ toString source.s0 ++ ",\"rows\":" ++ rowsJson rows ++
    ",\"passed\":" ++ bools passed ++ ",\"executed\":" ++ ints executed ++ "}"

def variantLine (id : String) (cert : Int → Int → Bool) (fallback : Int → Int) : String :=
  let r := run cert fallback source.s0 proposals disturbances
  logLine id r.1 r.2.1 r.2.2

end MonitorExport

open MonitorExport in
def main : IO Unit := do
  IO.println inputsLine
  IO.println (logLine "reference" source.rows source.passed source.executed)
  for (id, cert, fallback) in FormalVariants.Gsai01.Registry.tierP do
    IO.println (variantLine id cert fallback)
