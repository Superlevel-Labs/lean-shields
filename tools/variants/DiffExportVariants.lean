import Lean
import FormalVariants.Gsai01.Base
import FormalVariants.Gsai01.Registry

/-!
# What Lean answers for the gsai-01 reference and variants, for the check of their Python renderings
(FormalVariants/README.md, section 12)

`lake env lean --run tools/variants/DiffExportVariants.lean EXPORT`, after `lake build`, evaluates
the reference shield and the shield built on every accepted variant
(`FormalVariants.Gsai01.Registry`) at every point of one grid, and prints the answers.
`tools/variants/render_check.py` asks each Python rendering the same questions and classifies
every (point, rendering) pair.

EXPORT is the output of the case's existing differential exporter
(`tools/DiffExportGsaiFusion.lean`, which CI runs before this tool). The grid has three parts, in
this order:

1. The H1 grid: the safe states `x = 100, ..., 160` by the proposals `u = -22, ..., 22`, restated
   here because `tools/variants/H1Export.lean` is a tool and cannot be imported. The check
   compares Lean's answers on this part with the H1 export's pass sets, target by target, and
   the number of points, so a copy that changes the size or any target's answer at any point
   is found. The points' coordinates themselves are not compared.
2. The case's existing differential grid: the (state, proposal) pairs of EXPORT's
   `gsai-01-simplex-shield` records whose world is `standardWorld`, in first-seen order, without
   those already in part 1 and without repeats. That grid leaves the safe set, which H1's
   does not. Its other
   axes (the caller's fallback, the disturbance, other worlds) have no meaning for a variant,
   which is defined at the default world and has its own fallback. At the default world it
   holds one state outside the safe set, `x = 99`, and no proposal beyond `±21`.
3. An authored part (`authoredStates` by `authoredProposals`, without the points of parts 1 and
   2), fixed before any rendering was asked for, for what parts 1 and 2 leave out. A rendering
   claims to compute the certificate at every state and every proposal, and the safe set
   `100 ≤ x` has no upper end. The states: every `x` from 60 to 99, since the reference passes
   its last admissible proposal below the safe set at `x = 70` and a variant's last one is
   expected near it, and since below 100 the barrier `x - 100` is negative, which is where a
   transliteration of `Int.toNat`, of a natural-number subtraction or of a division goes wrong
   first; then 50, 10, 1, 0, -1, -100 and minus a million; above the H1 grid every `x` from 161
   to 170, then 180, 200, 500, 1000, a million and a thousand million; and five states of the
   H1 grid (100, 101, 130, 159, 160), for the proposals that grid does not reach. The
   proposals: every `u` from -25 to 25, which is the box `[-20, 20]` and five beyond each end;
   then 30, 50, 100, 1000, a million and a thousand million, with both signs.

A point is a state and a proposal. For each target the tool prints, per point: whether the state
is safe (the same for every target), the certificate's answer, the fallback at the state, and
whether `FormalCore.Shield.gate` executes the proposal. For a Tier P variant these are the
variant's own. For a Tier E variant they are the reference's, since a Tier E rendering must equal
the reference; the variant's own certificate is printed beside them (`own`) and must agree, which
`cert_eq` proves and the check confirms on the grid. A Tier E variant has no fallback of its own:
the reference's is used.

Output, one JSON object per line, depending on nothing but the built modules and EXPORT:

    {"grid":{"case":"gsai-01","params":"standardWorld","state":["x"],"action":["u"],"h1_points":2745,"existing_points":N,"authored_points":M,"points":2745+N+M,"order":"..."}}
    {"points":[[x,u],...]}
    {"safe":"<one 0 or 1 per point>"}
    {"id":"reference","tier":"R","cert":"...","own":"...","exec":"...","fallback":[...]}
    {"id":"V001","tier":"E",...}       one per entry of Registry.tierE, then of Registry.tierP

The file holds no `#eval`. It is a tool, not a library module. Exit 2 without EXPORT.
-/

namespace DiffExportVariants

open FormalCore.Shield
open FormalVariants.Gsai01
open FormalSafeguardedAI.SimplexShield (Safe standardWorld)
open Lean (Json)

def sourceCase : String := "gsai-01-simplex-shield"

/-- The reference's fallback. The line below has Lean check that it is the one the reference is
    certified with. -/
def refFallback : Int → Int := fun _ => 5

example : Certified refSpec refFallback := FormalInstances.Gsai01.certified_standard

/-- `lo, lo + 1, ..., hi`. -/
def span (lo hi : Int) : List Int :=
  (List.range (hi - lo + 1).toNat).map fun (k : Nat) => lo + Int.ofNat k

/-- Part 1: the H1 grid, states outer, proposals inner, as `tools/variants/H1Export.lean` has it. -/
def h1Points : Array (Int × Int) :=
  ((span 100 160).flatMap fun x => (span (-22) 22).map fun u => (x, u)).toArray

def intAt (j : Json) (key : String) : Option Int :=
  (j.getObjVal? key).toOption >>= fun v => v.getInt?.toOption

/-- The (state, proposal) of a line of the existing export, when the line is a record of this case
    at the default world. -/
def pointOf (line : String) : Option (Int × Int) := do
  guard (line.startsWith ("{\"case\":\"" ++ sourceCase ++ "\""))
  let j ← (Json.parse line).toOption
  let inp ← (j.getObjVal? "input").toOption
  let w ← (inp.getObjVal? "world").toOption
  guard (intAt w "b_min" == some standardWorld.bMin && intAt w "u_min" == some standardWorld.uMin &&
    intAt w "u_max" == some standardWorld.uMax && intAt w "d_worst" == some standardWorld.dWorst &&
    intAt w "alpha_num" == some standardWorld.alphaNum && intAt w "alpha_den" == some standardWorld.alphaDen)
  let x ← intAt inp "x"
  let u ← intAt inp "u_prop"
  pure (x, u)

/-- Part 2: the points of the existing export that part 1 does not hold, each once, in first-seen
    order; and how many records of the case the export held. -/
partial def existingPoints (path : System.FilePath) : IO (Array (Int × Int) × Nat) := do
  let h ← IO.FS.Handle.mk path IO.FS.Mode.read
  let mut seen : Std.HashSet (Int × Int) := h1Points.foldl (fun s p => s.insert p) {}
  let mut out : Array (Int × Int) := #[]
  let mut records := 0
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    if line.startsWith ("{\"case\":\"" ++ sourceCase ++ "\"") then
      records := records + 1
    match pointOf line with
    | some p =>
      if !seen.contains p then
        seen := seen.insert p
        out := out.push p
    | none => pure ()
  return (out, records)

/-- Part 3's states, in the order the docstring gives them. -/
def authoredStates : List Int :=
  span 60 99 ++ [50, 10, 1, 0, -1, -100, -1000000] ++
  span 161 170 ++ [180, 200, 500, 1000, 1000000, 1000000000] ++
  [100, 101, 130, 159, 160]

/-- Part 3's proposals. -/
def authoredProposals : List Int :=
  span (-25) 25 ++ [30, 50, 100, 1000, 1000000, 1000000000].flatMap fun m => [-m, m]

/-- Part 3: `authoredStates` by `authoredProposals`, states outer, without the points that the
    earlier parts hold. -/
def authoredPoints (earlier : Array (Int × Int)) : Array (Int × Int) := Id.run do
  let mut seen : Std.HashSet (Int × Int) := earlier.foldl (fun s p => s.insert p) {}
  let mut out : Array (Int × Int) := #[]
  for x in authoredStates do
    for u in authoredProposals do
      if !seen.contains (x, u) then
        seen := seen.insert (x, u)
        out := out.push (x, u)
  return out

def bits (xs : Array Bool) : String := Id.run do
  let mut out : String := ""
  for b in xs do
    out := out.push (if b then '1' else '0')
  return out

def ints (xs : Array Int) : String := "[" ++ ",".intercalate (xs.toList.map toString) ++ "]"

/-- One target's line: the certificate the rendering is held to (`cert`), the target's own
    certificate (`own`), the fallback at each point's state, and whether the gate executes the
    proposal. -/
def targetLine (id tier : String) (points : Array (Int × Int)) (cert own : Int → Int → Bool) (fallback : Int → Int) :
    String :=
  let spec := withCert cert
  "{\"id\":\"" ++ id ++ "\",\"tier\":\"" ++ tier ++ "\",\"cert\":\"" ++ bits (points.map fun (x, u) => cert x u) ++
    "\",\"own\":\"" ++ bits (points.map fun (x, u) => own x u) ++
    "\",\"exec\":\"" ++ bits (points.map fun (x, u) => decide (gate spec x u (fallback x) = u)) ++
    "\",\"fallback\":" ++ ints (points.map fun (x, _) => fallback x) ++ "}"

/-- Per point: is the state in the reference's safe set? -/
def safeBits (points : Array (Int × Int)) : String :=
  bits (points.map fun (x, _) => decide (Safe standardWorld x))

end DiffExportVariants

open DiffExportVariants in
def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let (existing, records) ← existingPoints path
    if records == 0 then
      IO.eprintln s!"DiffExportVariants: {path} holds no record of {sourceCase}"
      return 1
    let authored := authoredPoints (h1Points ++ existing)
    let points := h1Points ++ existing ++ authored
    IO.println ("{\"grid\":{\"case\":\"gsai-01\",\"params\":\"standardWorld\",\"state\":[\"x\"],\"action\":[\"u\"],\"h1_points\":" ++
      toString h1Points.size ++ ",\"existing_points\":" ++ toString existing.size ++ ",\"authored_points\":" ++
      toString authored.size ++ ",\"points\":" ++ toString points.size ++
      ",\"order\":\"the H1 grid in its own order, then the points of the existing differential export at the default world, " ++
      "first seen first, then the authored states by the authored proposals, states outer; no point twice\"}}")
    IO.println ("{\"points\":[" ++ ",".intercalate (points.toList.map fun (x, u) => "[" ++ toString x ++ "," ++ toString u ++ "]") ++ "]}")
    IO.println ("{\"safe\":\"" ++ safeBits points ++ "\"}")
    IO.println (targetLine "reference" "R" points FormalVariants.Gsai01.refCert FormalVariants.Gsai01.refCert refFallback)
    for (id, cert) in FormalVariants.Gsai01.Registry.tierE do
      IO.println (targetLine id "E" points FormalVariants.Gsai01.refCert cert refFallback)
    for (id, cert, fallback) in FormalVariants.Gsai01.Registry.tierP do
      IO.println (targetLine id "P" points cert cert fallback)
    return 0
  | _ =>
    IO.eprintln "usage: lake env lean --run tools/variants/DiffExportVariants.lean EXPORT   (EXPORT: the output of tools/DiffExportGsaiFusion.lean)"
    return 2
