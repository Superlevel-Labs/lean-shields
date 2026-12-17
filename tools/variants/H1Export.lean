import FormalVariants.Gsai01.Base
import FormalVariants.Gsai01.Registry

/-!
# H1's grid and the pass sets of the gsai-01 variants

`lake env lean --run tools/variants/H1Export.lean`, after `lake build`, evaluates the reference
certificate and the certificate of every accepted variant (`FormalVariants.Gsai01.Registry`) at
every point of one fixed grid and prints which points pass. Lean owns the grid: its constants
are the four below and nothing else reads or sets them.

The grid, at the case's default parameters (`standardWorld`):

* states `x = 100, ..., 160`: the safe states from the boundary `bMin = 100` to `bMin + 60`.
  Only safe states: `CertSound` constrains the next state only from a safe state. At an unsafe
  state it asks only that a certified action is admissible, and nothing of the next state.
* proposals `u = -22, ..., 22`: the actuator box `[-20, 20]` and two steps past each edge.

61 states by 45 proposals, 2,745 points.

Output, one JSON object per line, in a fixed order, depending on nothing but the built modules:

    {"grid":{"case":"gsai-01","world":"standardWorld","x":[100,160],"u":[-22,22],"points":2745,"order":"states outer, proposals inner"}}
    {"id":"reference","tier":"R","pass":"<2745 characters, 0 or 1>"}
    {"id":"V001","tier":"E","pass":"..."}        one per entry of Registry.tierE, then of Registry.tierP

Character `(x - 100) * 45 + (u + 22)` of `pass` is `1` when the certificate is `true` at state `x`
and proposal `u`. A certificate's pass set is the set of points with a `1`.
`tools/variants/metrics.py` computes H1, the Jaccard distance of two pass sets, from these lines.
H1 is a count on this grid, not a theorem about all states.

The file holds no `#eval`, which would print before `main`. It is a tool, not a library module:
nothing imports it, and it is elaborated only when it is run.
-/

namespace H1Export

open FormalVariants.Gsai01

def xMin : Int := 100
def xMax : Int := 160
def uMin : Int := -22
def uMax : Int := 22

/-- `lo, lo + 1, ..., hi`. -/
def span (lo hi : Int) : List Int :=
  (List.range (hi - lo + 1).toNat).map fun (k : Nat) => lo + Int.ofNat k

def states : List Int := span xMin xMax

def proposals : List Int := span uMin uMax

/-- One character per grid point, states outer, proposals inner. -/
def passString (cert : Int → Int → Bool) : String :=
  String.ofList (states.flatMap fun x => proposals.map fun u => if cert x u then '1' else '0')

def gridLine : String :=
  "{\"grid\":{\"case\":\"gsai-01\",\"world\":\"standardWorld\",\"x\":[" ++ toString xMin ++ "," ++ toString xMax ++
    "],\"u\":[" ++ toString uMin ++ "," ++ toString uMax ++ "],\"points\":" ++
    toString (states.length * proposals.length) ++ ",\"order\":\"states outer, proposals inner\"}}"

/-- A pass-set line. The ids are `reference` and the registry's `V<nnn>` strings, which need no
    JSON escaping. -/
def passLine (id tier : String) (cert : Int → Int → Bool) : String :=
  "{\"id\":\"" ++ id ++ "\",\"tier\":\"" ++ tier ++ "\",\"pass\":\"" ++ passString cert ++ "\"}"

end H1Export

open H1Export in
def main : IO Unit := do
  IO.println gridLine
  IO.println (passLine "reference" "R" FormalVariants.Gsai01.refCert)
  for (id, cert) in FormalVariants.Gsai01.Registry.tierE do
    IO.println (passLine id "E" cert)
  for (id, cert, _) in FormalVariants.Gsai01.Registry.tierP do
    IO.println (passLine id "P" cert)
