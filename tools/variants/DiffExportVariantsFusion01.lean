import Lean
import FormalVariants.Fusion01.Base
import FormalVariants.Fusion01.Registry

/-!
# What Lean answers for the fusion-01 reference and variants, for the check of their Python renderings
(FormalVariants/README.md, section 12)

`lake env lean --run tools/variants/DiffExportVariantsFusion01.lean EXPORT`, after `lake build`.
It is `tools/variants/DiffExportVariants.lean` for the second case; that file's docstring gives
the method and the output's form. What differs here:

* EXPORT is the output of `tools/DiffExport.lean`, which holds this case's existing differential
  grid (`fusion-01-torax-cbf-shield`), all of it at `defaultTokamak`.
* Part 1 restates the grid of `tools/variants/H1ExportFusion01.lean`: 81 safe states given by
  their four barrier values, by 1,225 actuator commands.
* Part 2, this case's existing grid, holds states on every side of the safe envelope and
  commands on every side of the box, but all of them near: no barrier is below -11, no command
  is more than one unit outside the box, and no state coordinate is zero or negative.
* Part 3, authored and fixed before any rendering was asked for, is the far part
  (`authoredStates` by `authoredCommands`, without the points of parts 1 and 2). The states:
  every combination of far below, inside and far above for the four coordinates (-1000, an
  interior value, 1000; the interior state is `ne = 50, w_th = 100, ip = 80, q0 = 150`), and
  then each coordinate alone, the others interior, at -1, at 0, at a value some tens past its
  limit (`ne = 120`, `w_th = 200`, `ip = 130`, `q0 = 60`), at minus a million and at a million.
  Zero and the negative values are there because a transliteration of `Int.natAbs`, of
  `Int.toNat` or of a division is first wrong at a sign. Some of these states are safe, with
  negative coordinates, so the reference passes commands at them. The commands: every
  combination of -1000, 0 and 1000 for the three steps; each step alone at a value some units
  past the H1 grid's (`±25`, `±30`, `±20`) and at a million, with both signs; and the eight
  corners of the box.
* A point is a state and a command, printed as seven integers in the order of a rendering's
  parameters: `ne, w_th, ip, q0, d_fuel, d_heat, d_ip`. A fallback is printed as three integers.

    {"grid":{"case":"fusion-01","params":"defaultTokamak","state":["ne","w_th","ip","q0"],"action":["d_fuel","d_heat","d_ip"],"h1_points":99225,"existing_points":N,"authored_points":M,"points":99225+N+M,"order":"..."}}

The file holds no `#eval`. It is a tool, not a library module. Exit 2 without EXPORT.
-/

namespace DiffExportVariantsFusion01

open FormalCore.Shield
open FormalVariants.Fusion01
open FormalFusion.ToraxCbfShield (ToraxState ToraxActuator SafeEnvelope defaultTokamak defaultProtectiveFallback)
open Lean (Json)

def sourceCase : String := "fusion-01-torax-cbf-shield"

/-- The reference's fallback. The line below has Lean check that it is the one the reference is
    certified with. -/
def refFallback : ToraxState → ToraxActuator := fun _ => defaultProtectiveFallback

example : Certified refSpec refFallback := FormalInstances.Fusion01.certified_default

/-- A point: the state, then the command. -/
abbrev Point := (Int × Int × Int × Int) × (Int × Int × Int)

def stateOf (p : Point) : ToraxState := { ne := p.1.1, wTh := p.1.2.1, ip := p.1.2.2.1, q0 := p.1.2.2.2 }

def commandOf (p : Point) : ToraxActuator := { dFuel := p.2.1, dHeat := p.2.2.1, dIp := p.2.2.2 }

/-- `lo, lo + 1, ..., hi`. -/
def span (lo hi : Int) : List Int :=
  (List.range (hi - lo + 1).toNat).map fun (k : Nat) => lo + Int.ofNat k

/-- Part 1: the H1 grid of `tools/variants/H1ExportFusion01.lean`, in its order: the four barrier
    values outermost (Greenwald, beta, q0, q95), then the fuel, heat and current steps. A state is
    built from its barrier values as that file builds it. -/
def h1Points : Array Point := Id.run do
  let mut out : Array Point := #[]
  for g in [(0 : Int), 7, 30] do
    for b in [(0 : Int), 9, 50] do
      for q in [(0 : Int), 6, 30] do
        for z in [(0 : Int), 10, 60] do
          let ip := 100 - z / 2
          let state : Int × Int × Int × Int := (ip - 2 - g, 2 * ip - 10 - b, ip, 100 + q)
          for f in [(-17 : Int), -15, -5, 0, 5, 15, 17] do
            for h in [(-22 : Int), -20, -8, 0, 8, 20, 22] do
              for i in span (-12) 12 do
                out := out.push (state, (f, h, i))
  return out

def intAt (j : Json) (key : String) : Option Int :=
  (j.getObjVal? key).toOption >>= fun v => v.getInt?.toOption

/-- Are these the default parameters, field by field? -/
def isDefault (p : Json) : Bool :=
  let d := defaultTokamak
  intAt p "k_greenwald" == some d.kGreenwald && intAt p "margin_ne" == some d.marginNe &&
  intAt p "k_beta" == some d.kBeta && intAt p "margin_beta" == some d.marginBeta &&
  intAt p "q0_min" == some d.q0Min && intAt p "q95_base" == some d.q95Base &&
  intAt p "k_q95" == some d.kQ95 && intAt p "q95_min" == some d.q95Min &&
  intAt p "d_fuel_min" == some d.dFuelMin && intAt p "d_fuel_max" == some d.dFuelMax &&
  intAt p "d_heat_min" == some d.dHeatMin && intAt p "d_heat_max" == some d.dHeatMax &&
  intAt p "d_ip_min" == some d.dIpMin && intAt p "d_ip_max" == some d.dIpMax &&
  intAt p "d_ne_worst" == some d.dNeWorst && intAt p "d_w_th_worst" == some d.dWThWorst &&
  intAt p "d_q0_worst" == some d.dQ0Worst

/-- The (state, command) of a line of the existing export, when the line is a record of this case
    at the default parameters. -/
def pointOf (line : String) : Option Point := do
  guard (line.startsWith ("{\"case\":\"" ++ sourceCase ++ "\""))
  let j ← (Json.parse line).toOption
  let inp ← (j.getObjVal? "input").toOption
  let params ← (inp.getObjVal? "params").toOption
  guard (isDefault params)
  let s ← (inp.getObjVal? "state").toOption
  let u ← (inp.getObjVal? "u_prop").toOption
  let ne ← intAt s "ne"
  let wTh ← intAt s "w_th"
  let ip ← intAt s "ip"
  let q0 ← intAt s "q0"
  let dFuel ← intAt u "d_fuel"
  let dHeat ← intAt u "d_heat"
  let dIp ← intAt u "d_ip"
  pure ((ne, wTh, ip, q0), (dFuel, dHeat, dIp))

/-- Part 2: the points of the existing export that part 1 does not hold, each once, in first-seen
    order; and how many records of the case the export held. -/
partial def existingPoints (path : System.FilePath) : IO (Array Point × Nat) := do
  let h ← IO.FS.Handle.mk path IO.FS.Mode.read
  let mut seen : Std.HashSet Point := h1Points.foldl (fun s p => s.insert p) {}
  let mut out : Array Point := #[]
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

/-- Part 3's interior state: safe, with every barrier some tens above 0. -/
def interior : Int × Int × Int × Int := (50, 100, 80, 150)

/-- Part 3's states, in the order the docstring gives them. -/
def authoredStates : List (Int × Int × Int × Int) :=
  let far : List (Int × Int × Int × Int) :=
    [(-1000 : Int), interior.1, 1000].flatMap fun ne =>
      [(-1000 : Int), interior.2.1, 1000].flatMap fun wTh =>
        [(-1000 : Int), interior.2.2.1, 1000].flatMap fun ip =>
          [(-1000 : Int), interior.2.2.2, 1000].map fun q0 => (ne, wTh, ip, q0)
  let alone : List (Int × Int × Int × Int) :=
    ([(-1 : Int), 0, 120, -1000000, 1000000].map fun v => (v, interior.2.1, interior.2.2.1, interior.2.2.2)) ++
    ([(-1 : Int), 0, 200, -1000000, 1000000].map fun v => (interior.1, v, interior.2.2.1, interior.2.2.2)) ++
    ([(-1 : Int), 0, 130, -1000000, 1000000].map fun v => (interior.1, interior.2.1, v, interior.2.2.2)) ++
    ([(-1 : Int), 0, 60, -1000000, 1000000].map fun v => (interior.1, interior.2.1, interior.2.2.1, v))
  far ++ alone

/-- Part 3's commands. -/
def authoredCommands : List (Int × Int × Int) :=
  let far : List (Int × Int × Int) :=
    [(-1000 : Int), 0, 1000].flatMap fun f => [(-1000 : Int), 0, 1000].flatMap fun h =>
      [(-1000 : Int), 0, 1000].map fun i => (f, h, i)
  let alone : List (Int × Int × Int) :=
    ([(-25 : Int), 25, -1000000, 1000000].map fun v => (v, 0, 0)) ++
    ([(-30 : Int), 30, -1000000, 1000000].map fun v => (0, v, 0)) ++
    ([(-20 : Int), 20, -1000000, 1000000].map fun v => (0, 0, v))
  let corners : List (Int × Int × Int) :=
    [(-15 : Int), 15].flatMap fun f => [(-20 : Int), 20].flatMap fun h => [(-10 : Int), 10].map fun i => (f, h, i)
  far ++ alone ++ corners

/-- Part 3: `authoredStates` by `authoredCommands`, states outer, without the points that the
    earlier parts hold. -/
def authoredPoints (earlier : Array Point) : Array Point := Id.run do
  let mut seen : Std.HashSet Point := earlier.foldl (fun s p => s.insert p) {}
  let mut out : Array Point := #[]
  for s in authoredStates do
    for u in authoredCommands do
      if !seen.contains (s, u) then
        seen := seen.insert (s, u)
        out := out.push (s, u)
  return out

def bits (xs : Array Bool) : String := Id.run do
  let mut out : String := ""
  for b in xs do
    out := out.push (if b then '1' else '0')
  return out

def triple (u : ToraxActuator) : String :=
  "[" ++ toString u.dFuel ++ "," ++ toString u.dHeat ++ "," ++ toString u.dIp ++ "]"

def pointJson (p : Point) : String :=
  let s := stateOf p
  let u := commandOf p
  "[" ++ toString s.ne ++ "," ++ toString s.wTh ++ "," ++ toString s.ip ++ "," ++ toString s.q0 ++ "," ++
    toString u.dFuel ++ "," ++ toString u.dHeat ++ "," ++ toString u.dIp ++ "]"

def joined (parts : Array String) : String := Id.run do
  let mut out : String := "["
  let mut first := true
  for p in parts do
    if !first then out := out.push ','
    out := out ++ p
    first := false
  return out.push ']'

/-- One target's line: the certificate the rendering is held to (`cert`), the target's own
    certificate (`own`), the fallback at each point's state, and whether the gate executes the
    command. -/
def targetLine (id tier : String) (points : Array Point) (cert own : ToraxState → ToraxActuator → Bool)
    (fallback : ToraxState → ToraxActuator) : String :=
  let spec := withCert cert
  "{\"id\":\"" ++ id ++ "\",\"tier\":\"" ++ tier ++ "\",\"cert\":\"" ++ bits (points.map fun p => cert (stateOf p) (commandOf p)) ++
    "\",\"own\":\"" ++ bits (points.map fun p => own (stateOf p) (commandOf p)) ++
    "\",\"exec\":\"" ++ bits (points.map fun p => decide (gate spec (stateOf p) (commandOf p) (fallback (stateOf p)) = commandOf p)) ++
    "\",\"fallback\":" ++ joined (points.map fun p => triple (fallback (stateOf p))) ++ "}"

/-- Per point: is the state in the reference's safe envelope? -/
def safeBits (points : Array Point) : String :=
  bits (points.map fun p => decide (SafeEnvelope defaultTokamak (stateOf p)))

def gridLine (h1 existing authored : Nat) : String :=
  "{\"grid\":{\"case\":\"fusion-01\",\"params\":\"defaultTokamak\",\"state\":[\"ne\",\"w_th\",\"ip\",\"q0\"]," ++
    "\"action\":[\"d_fuel\",\"d_heat\",\"d_ip\"],\"h1_points\":" ++ toString h1 ++ ",\"existing_points\":" ++ toString existing ++
    ",\"authored_points\":" ++ toString authored ++ ",\"points\":" ++ toString (h1 + existing + authored) ++
    ",\"order\":\"the H1 grid in its own order, then the points of the existing differential export at the default " ++
    "parameters, first seen first, then the authored states by the authored commands, states outer; no point twice\"}}"

end DiffExportVariantsFusion01

open DiffExportVariantsFusion01 in
def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let (existing, records) ← existingPoints path
    if records == 0 then
      IO.eprintln s!"DiffExportVariantsFusion01: {path} holds no record of {sourceCase}"
      return 1
    let authored := authoredPoints (h1Points ++ existing)
    let points := h1Points ++ existing ++ authored
    IO.println (gridLine h1Points.size existing.size authored.size)
    IO.println ("{\"points\":" ++ joined (points.map pointJson) ++ "}")
    IO.println ("{\"safe\":\"" ++ safeBits points ++ "\"}")
    IO.println (targetLine "reference" "R" points FormalVariants.Fusion01.refCert FormalVariants.Fusion01.refCert refFallback)
    for (id, cert) in FormalVariants.Fusion01.Registry.tierE do
      IO.println (targetLine id "E" points FormalVariants.Fusion01.refCert cert refFallback)
    for (id, cert, fallback) in FormalVariants.Fusion01.Registry.tierP do
      IO.println (targetLine id "P" points cert cert fallback)
    return 0
  | _ =>
    IO.eprintln "usage: lake env lean --run tools/variants/DiffExportVariantsFusion01.lean EXPORT   (EXPORT: the output of tools/DiffExport.lean)"
    return 2
