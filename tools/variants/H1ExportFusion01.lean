import FormalVariants.Fusion01.Base
import FormalVariants.Fusion01.Registry

/-!
# H1's grid and the pass sets of the fusion-01 variants

`lake env lean --run tools/variants/H1ExportFusion01.lean`, after `lake build`, evaluates the
reference certificate and the certificate of every accepted variant
(`FormalVariants.Fusion01.Registry`) at every point of one fixed grid and prints which points
pass. Lean owns the grid: its constants are the seven lists below and nothing else reads or sets
them.

The grid, at the case's default parameters (`defaultTokamak`):

* states, by the values of the four barriers. A state is fixed by them: `bQ95 = 200 - 2 * ip`
  gives `ip`, then `bGreenwald = ip - ne - 2`, `bBeta = 2 * ip - wTh - 10` and `bQ0 = q0 - 100`
  give the rest. Each barrier takes three values: 0, on its boundary; a small one; and one so
  large that the barrier refuses no command of the actuator box. 81 states, all safe (each
  barrier value is at least 0), all with positive `ne`, `wTh`, `ip` and `q0`. Only safe states:
  `CertSound` constrains the next state only from a safe state. At an unsafe state it asks only
  that a certified command is admissible, and nothing of the next state.
* actuator commands: `dIp = -12, ..., 12`, the box `[-10, 10]` and two steps past each edge, every
  value; `dFuel` and `dHeat` at seven values each, the box's edges, two steps past each, the
  reference fallback's value, its negative, and 0. 1,225 commands. The current enters all four
  barrier conditions, so its unit step moves each condition's boundary across the grid one unit
  at a time (two for the beta condition, where the small barrier value is odd and the others
  even, so both parities occur).

81 states by 1,225 commands, 99,225 points. Unlike the gsai-01 grid this one does not hold every
command of the box: the box has 26,691.

`statesOk` has Lean check, for every grid state, that it is in `SafeEnvelope defaultTokamak` and
that its four barrier values are the ones its place in the grid says. `main` prints nothing but
an error, and exits 1, when that fails.

Output, one JSON object per line, in a fixed order, depending on nothing but the built modules:

    {"grid":{"case":"fusion-01","params":"defaultTokamak","axes":[["greenwald",[0,7,30]],...,["dIp",[-12,...,12]]],"states":81,"points":99225,"states_ok":true,"order":"axes in the order listed, the first outermost"}}
    {"id":"reference","tier":"R","pass":"<99225 characters, 0 or 1>"}
    {"id":"V001","tier":"E","pass":"..."}        one per entry of Registry.tierE, then of Registry.tierP

A point's place in `pass` is its index with the axes as digits, the first axis the most
significant. `tools/variants/metrics.py` computes H1, the Jaccard distance of two pass sets, from
these lines. H1 is a count on this grid, not a theorem about all states.

The file holds no `#eval`, which would print before `main`. It is a tool, not a library module:
nothing imports it, and it is elaborated only when it is run.
-/

namespace H1ExportFusion01

open FormalFusion.ToraxCbfShield (ToraxState ToraxActuator SafeEnvelope bGreenwald bBeta bQ0 bQ95 defaultTokamak)

/-- `lo, lo + 1, ..., hi`. -/
def span (lo hi : Int) : List Int :=
  (List.range (hi - lo + 1).toNat).map fun (k : Nat) => lo + Int.ofNat k

def greenwald : List Int := [0, 7, 30]
def beta : List Int := [0, 9, 50]
def q0 : List Int := [0, 6, 30]
def q95 : List Int := [0, 10, 60]
def dFuel : List Int := [-17, -15, -5, 0, 5, 15, 17]
def dHeat : List Int := [-22, -20, -8, 0, 8, 20, 22]
def dIp : List Int := span (-12) 12

/-- The state whose four barrier values, at `defaultTokamak`, are `g`, `b`, `q` and `z` (`z` even). -/
def stateOf (g b q z : Int) : ToraxState :=
  let ip := 100 - z / 2
  { ne := ip - 2 - g, wTh := 2 * ip - 10 - b, ip := ip, q0 := 100 + q }

/-- The barrier values of each grid state, in grid order. -/
def barrierValues : List (Int × Int × Int × Int) :=
  greenwald.flatMap fun g => beta.flatMap fun b => q0.flatMap fun q => q95.map fun z => (g, b, q, z)

def states : List ToraxState := barrierValues.map fun (g, b, q, z) => stateOf g b q z

def commands : List ToraxActuator :=
  dFuel.flatMap fun f => dHeat.flatMap fun h => dIp.map fun i => { dFuel := f, dHeat := h, dIp := i }

/-- Every grid state is safe and has the barrier values of its place in the grid. -/
def statesOk : Bool :=
  barrierValues.all fun (g, b, q, z) =>
    let s := stateOf g b q z
    decide (SafeEnvelope defaultTokamak s) && bGreenwald defaultTokamak s == g && bBeta defaultTokamak s == b &&
      bQ0 defaultTokamak s == q && bQ95 defaultTokamak s == z

/-- One character per grid point, states outer, commands inner. -/
def passString (cert : ToraxState → ToraxActuator → Bool) : String := Id.run do
  let mut out : String := ""
  for s in states do
    for u in commands do
      out := out.push (if cert s u then '1' else '0')
  return out

def ints (xs : List Int) : String := "[" ++ ",".intercalate (xs.map toString) ++ "]"

def axis (name : String) (values : List Int) : String := "[\"" ++ name ++ "\"," ++ ints values ++ "]"

def gridLine : String :=
  "{\"grid\":{\"case\":\"fusion-01\",\"params\":\"defaultTokamak\",\"axes\":[" ++
    ",".intercalate [axis "greenwald" greenwald, axis "beta" beta, axis "q0" q0, axis "q95" q95,
      axis "dFuel" dFuel, axis "dHeat" dHeat, axis "dIp" dIp] ++
    "],\"states\":" ++ toString states.length ++ ",\"points\":" ++ toString (states.length * commands.length) ++
    ",\"states_ok\":" ++ (if statesOk then "true" else "false") ++
    ",\"order\":\"axes in the order listed, the first outermost\"}}"

/-- A pass-set line. The ids are `reference` and the registry's `V<nnn>` strings, which need no
    JSON escaping. -/
def passLine (id tier : String) (cert : ToraxState → ToraxActuator → Bool) : String :=
  "{\"id\":\"" ++ id ++ "\",\"tier\":\"" ++ tier ++ "\",\"pass\":\"" ++ passString cert ++ "\"}"

end H1ExportFusion01

open H1ExportFusion01 in
def main : IO UInt32 := do
  if !statesOk then
    IO.eprintln "H1ExportFusion01: a grid state is not safe, or its barrier values are not those of its place in the grid"
    return 1
  IO.println gridLine
  IO.println (passLine "reference" "R" FormalVariants.Fusion01.refCert)
  for (id, cert) in FormalVariants.Fusion01.Registry.tierE do
    IO.println (passLine id "E" cert)
  for (id, cert, _) in FormalVariants.Fusion01.Registry.tierP do
    IO.println (passLine id "P" cert)
  return 0
