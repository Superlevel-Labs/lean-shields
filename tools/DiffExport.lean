import Lean
import FormalFusion.ToraxCbfShield
-- Public subset: cut down from the private repository's file of the same path.
-- Kept, its code unchanged: the fusion-01 section. Removed: the section of a case that is not in
-- this tree, with the import and the call in `main` that went with it. The comments are rewritten
-- to describe the code that is here.

/-!
# The fusion-01 differential grid

`lake env lean --run tools/DiffExport.lean` writes one JSON object per line to stdout. Each line
is one sample: the parameters `defaultTokamak`, a state, a proposal, a fallback and a disturbance,
and what the case's own Lean definitions compute for them.
`tools/variants/DiffExportVariantsFusion01.lean` reads the output: its (state, proposal) pairs
go into that tool's grid. The legacy module is imported unchanged.

Lean owns the grid. For every barrier the grid holds current states whose barrier value is -1, 0
and +1 (the q95 barrier is always even, so there -2 and +2 stand in), and for every actuator-box
edge it holds proposal components at the bound and one step either side. Disturbances sit at the
envelope bound and one step either side, and at 0 and -1.

The fallback is an input, so the grid varies it as well. Each fallback component sits at Lean's
box edges and one step either side. Each such fallback goes with a proposal that the box does not
admit, so that the gate executes the fallback, and with proposals inside the box, some that Lean
certifies at their state and some that it refuses (`fusionFbProps`, `fusionFbCertProps`). That
sweep runs at the worst disturbance and with none, and, with the proposal that the box does not
admit, also at (-1, -1, -1) and (1, 1, 1). The grid also runs with a second whole fallback, which
Lean certifies at some states and not at others.

The axes are documented where the grid is built. No input appears twice.

Records come out in a fixed order and nothing depends on time or hashing, so two runs print the
same bytes.

Not imported by `tools/AxiomReport.lean`; `tools/` holds no library module, so this file is not
built by `lake build` and is excluded from the orphan check in `tools/gen_axiom_report.py`.
-/

open Lean (Json toJson)

namespace DiffExport

/-- `lo, lo + 1, ..., hi`. -/
def intsFrom (lo hi : Int) : List Int :=
  (List.range (hi - lo + 1).toNat).map (fun (i : Nat) => lo + (i : Int))

/-- The decision string of a record: the proposal passes only if the gate passes it. -/
def decisionJ (passed : Bool) : Json :=
  Json.str (if passed then "CERTIFIED_PASS_THROUGH" else "FALLBACK_OVERRIDE")

/-! ## fusion-01: `FormalFusion.ToraxCbfShield` at `defaultTokamak` -/
section Fusion01
open FormalFusion.ToraxCbfShield

def fusionCase : String := "fusion-01-torax-cbf-shield"
def p : TokamakParams := defaultTokamak
def fb : ToraxActuator := defaultProtectiveFallback
/-- A second fallback, the module's `coordinatedFallbackAction` (-5, 0, 0). Its worst-case next
Greenwald, Troyon and q0 barriers are the current ones +2, -4 and -2, and its q95 barrier is the
current one, so it is certified only where those four stay at 0 or above. `fb` keeps the first
three and raises q95 by 4. -/
def fb2 : ToraxActuator := coordinatedFallbackAction

def paramsJ (p : TokamakParams) : Json :=
  Json.mkObj [("k_greenwald", toJson p.kGreenwald), ("margin_ne", toJson p.marginNe),
    ("k_beta", toJson p.kBeta), ("margin_beta", toJson p.marginBeta), ("q0_min", toJson p.q0Min),
    ("q95_base", toJson p.q95Base), ("k_q95", toJson p.kQ95), ("q95_min", toJson p.q95Min),
    ("d_fuel_min", toJson p.dFuelMin), ("d_fuel_max", toJson p.dFuelMax),
    ("d_heat_min", toJson p.dHeatMin), ("d_heat_max", toJson p.dHeatMax),
    ("d_ip_min", toJson p.dIpMin), ("d_ip_max", toJson p.dIpMax),
    ("d_ne_worst", toJson p.dNeWorst), ("d_w_th_worst", toJson p.dWThWorst),
    ("d_q0_worst", toJson p.dQ0Worst)]

def stateJ (s : ToraxState) : Json :=
  Json.mkObj [("ne", toJson s.ne), ("w_th", toJson s.wTh), ("ip", toJson s.ip), ("q0", toJson s.q0)]

def actJ (u : ToraxActuator) : Json :=
  Json.mkObj [("d_fuel", toJson u.dFuel), ("d_heat", toJson u.dHeat), ("d_ip", toJson u.dIp)]

def distJ (d : ToraxDisturbance) : Json :=
  Json.mkObj [("d_ne", toJson d.dNe), ("d_w_th", toJson d.dWTh), ("d_q0", toJson d.dQ0)]

def barriersJ (s : ToraxState) : Json :=
  Json.mkObj [("greenwald", toJson (bGreenwald p s)), ("beta", toJson (bBeta p s)),
    ("q95", toJson (bQ95 p s)), ("q0", toJson (bQ0 p s))]

/-- `theorem_pre` is the hypotheses of `joint_cbf_simplex_preserves_envelope`, the one-step theorem
about the gate: `ValidDisturbance p d` and `jointCertValid p s uFallback`. It feeds
the trajectory headline `torax_simplex_joint_safety`, which inducts over it and also needs a safe
initial state and a viable fallback. A record holds one step, so `theorem_pre` says whether the
one-step theorem applies to it. -/
def fusionRecord (s : ToraxState) (u uFb : ToraxActuator) (d : ToraxDisturbance) : Json :=
  let propCert := jointCertValid p s u
  let fbCert := jointCertValid p s uFb
  let uExec := toraxSimplexGate p s u uFb
  let sNext := step s uExec d
  Json.mkObj [
    ("case", Json.str fusionCase),
    ("input", Json.mkObj [("params", paramsJ p), ("state", stateJ s), ("u_prop", actJ u),
      ("u_fallback", actJ uFb), ("d_actual", distJ d)]),
    ("lean", Json.mkObj [
      ("theorem_pre", toJson (decide (ValidDisturbance p d) && fbCert)),
      ("state_safe", toJson (decide (SafeEnvelope p s))),
      ("barriers", barriersJ s),
      ("prop_certified", toJson propCert),
      ("fallback_certified", toJson fbCert),
      ("decision", decisionJ propCert),
      ("u_exec", actJ uExec),
      ("next_state", stateJ sNext),
      ("next_barriers", barriersJ sNext)])]

/-- The state at plasma current `ip` whose Greenwald, Troyon and q0 barriers are `g`, `b` and `q`. -/
def fusionState (ip g b q : Int) : ToraxState :=
  { ne := p.kGreenwald * ip - p.marginNe - g
    wTh := p.kBeta * ip - p.marginBeta - b
    ip := ip
    q0 := p.q0Min + q }

/-- `ip` sets the q95 barrier `(q95Base - kQ95 * ip) - q95Min = 200 - 2 * ip`: 160, 2, 0, -2. That
barrier is always even, so -2 and +2 stand in for -1 and +1. -/
def fusionIps : List Int := [20, 99, 100, 101]
/-- Greenwald barrier values: -1, 0 and +1 straddle Lean's limit; -3 and -2 lie further outside
the envelope, and 3, 4 and 10 inside it. -/
def fusionGs : List Int := [-3, -2, -1, 0, 1, 3, 4, 10]
/-- Troyon barrier values: -1, 0 and +1 straddle Lean's limit; -11, -10 and -9 lie further outside
the envelope, and 20 inside it. -/
def fusionBs : List Int := [-11, -10, -9, -1, 0, 1, 20]
/-- q0 barrier values: -1, 0 and +1 straddle Lean's limit, q0 ≥ 100; 4, 5 and 6 lie inside the
envelope. -/
def fusionQs : List Int := [-1, 0, 1, 4, 5, 6]

/-- Each actuator component alone, at every value from one below its box bound to one above,
with the other two held at `c`'s values. This hits every box edge at the bound and one step either
side. -/
def sweepAround (c : ToraxActuator) : List ToraxActuator :=
  ((intsFrom (p.dFuelMin - 1) (p.dFuelMax + 1)).map (fun v => { c with dFuel := v }) ++
   (intsFrom (p.dHeatMin - 1) (p.dHeatMax + 1)).map (fun v => { c with dHeat := v }) ++
   (intsFrom (p.dIpMin - 1) (p.dIpMax + 1)).map (fun v => { c with dIp := v })).eraseDups

/-- The sweep around the fallback. At every state of the first sub-grid it moves the worst-case next
Greenwald, Troyon and q0 barriers through 0. The worst-case next q95 barrier, `bQ95 - 2 * dIp`,
passes through 0 only at `ip` 99, 100 and 101; at `ip = 20` it stays between 138 and 182. The
second sub-grid runs the sweep at `fusionRoomy`. -/
def fusionSweep : List ToraxActuator := sweepAround fb

/-- One component's box edges (bound and one step either side) and the fallback's value. -/
def boxEdges (lo hi mid : Int) : List Int := [lo - 1, lo, lo + 1, mid, hi - 1, hi, hi + 1]

/-- A state far from every barrier: every proposal inside the box is certified there, so only
admissibility decides the corners and the sweep. -/
def fusionRoomy : ToraxState := fusionState 60 40 60 20

/-- Every combination of each component's box edges, at `fusionRoomy`. -/
def fusionCorners : List ToraxActuator :=
  (boxEdges p.dFuelMin p.dFuelMax fb.dFuel).flatMap fun f =>
    (boxEdges p.dHeatMin p.dHeatMax fb.dHeat).flatMap fun h =>
      (boxEdges p.dIpMin p.dIpMax fb.dIp).map fun i => { dFuel := f, dHeat := h, dIp := i }

/-- States for `fb2`: `fusionRoomy`, then from it one barrier at a time, so that each of `fb2`'s
worst-case next barriers sits at -1, 0 and +1: Greenwald -3, -2, -1; Troyon 3, 4, 5; q0 1, 2, 3;
and `ip` 99, 100, 101 (q95 2, 0, -2). The q0 barriers 5 to 8 lie further inside the envelope. -/
def fusionFb2States : List ToraxState :=
  [fusionRoomy] ++ [-3, -2, -1].map (fun g => fusionState 60 g 60 20) ++
    [3, 4, 5].map (fun b => fusionState 60 40 b 20) ++
    [1, 2, 3, 5, 6, 7, 8].map (fun q => fusionState 60 40 60 q) ++
    [99, 100, 101].map (fun ip => fusionState ip 40 60 20)

/-- A proposal that the box does not admit: `dFuel` one past Lean's bound. With it the gate
always executes the fallback. -/
def fusionNoProp : ToraxActuator := { dFuel := p.dFuelMax + 1, dHeat := 0, dIp := 0 }

/-- States for the fallback sweep, `sweepAround fb` as the fallback. At `fusionRoomy` Lean
certifies every fallback inside its box, so only the box decides. Each of the next four states
moves one barrier of `fusionRoomy`, and the sweep of one fallback component takes that barrier's
worst-case next value through 0. With the other two components at `fb`'s values it is:
- Greenwald 0, at `ip` 60: `-5 - dFuel`;
- Troyon 0: `-8 - dHeat`;
- q0 barrier 5: `3 - dIp`;
- `ip` 100, q95 barrier 0: `-2 * dIp`.
The last two states have Greenwald barrier -2 and Troyon barrier -10. Lean puts them outside its
envelope. -/
def fusionFbStates : List ToraxState :=
  [fusionRoomy, fusionState 60 0 60 20, fusionState 60 40 0 20, fusionState 60 40 60 5,
   fusionState 100 40 60 20, fusionState 60 (-2) 60 20, fusionState 60 40 (-10) 20]

/-- With each state of `fusionFbStates`, in order, a proposal inside the box. At `fusionRoomy` it
is the zero action, which the gate passes there. At the other states it is (5, 0, 0) at Greenwald
0 and -2, (0, 10, 0) at Troyon 0 and -10, and (0, 0, 1) at q0 barrier 5 and at `ip` 100. Lean
refuses all of them except (0, 0, 1) at q0 barrier 5, which it certifies. -/
def fusionFbProps : List ToraxActuator :=
  [{ dFuel := 0, dHeat := 0, dIp := 0 }, { dFuel := 5, dHeat := 0, dIp := 0 },
   { dFuel := 0, dHeat := 10, dIp := 0 }, { dFuel := 0, dHeat := 0, dIp := 1 },
   { dFuel := 0, dHeat := 0, dIp := 1 }, { dFuel := 5, dHeat := 0, dIp := 0 },
   { dFuel := 0, dHeat := 10, dIp := 0 }]

/-- With each state of `fusionFbStates` after `fusionRoomy`, in order, a proposal that Lean
certifies there: (-5, 0, 0) at Greenwald 0, (0, -10, 0) at Troyon 0, (0, 0, -2) at q0 barrier 5,
the zero action at `ip` 100, (-5, 0, 0) at Greenwald -2, and (0, -10, 2) at Troyon -10. -/
def fusionFbCertProps : List ToraxActuator :=
  [{ dFuel := -5, dHeat := 0, dIp := 0 }, { dFuel := 0, dHeat := -10, dIp := 0 },
   { dFuel := 0, dHeat := 0, dIp := -2 }, { dFuel := 0, dHeat := 0, dIp := 0 },
   { dFuel := -5, dHeat := 0, dIp := 0 }, { dFuel := 0, dHeat := -10, dIp := 2 }]

/-- Disturbance components at -1 and 0, and at the envelope bound and one step either side.
Lean's `ValidDisturbance` has no lower bound. -/
def fusionDists : List ToraxDisturbance :=
  (([-1, 0, p.dNeWorst - 1, p.dNeWorst, p.dNeWorst + 1].eraseDups).flatMap fun a =>
    ([-1, 0, p.dWThWorst - 1, p.dWThWorst, p.dWThWorst + 1].eraseDups).flatMap fun b =>
      ([-1, 0, p.dQ0Worst - 1, p.dQ0Worst, p.dQ0Worst + 1].eraseDups).map fun c =>
        { dNe := a, dWTh := b, dQ0 := c })

/-- Six sub-grids, in this order. The first three use `fb` as the fallback.
1. states `fusionIps × fusionGs × fusionBs × fusionQs` × `fusionSweep`, at the worst disturbance;
2. `fusionRoomy` × every box corner, then the points of `fusionSweep` that are not corners, at the
   worst disturbance;
3. states at `ip = 100` with each of the other three barriers at -1, 0 or +1, and `fusionRoomy`,
   × {fallback, zero action} × `fusionDists`, without the fallback at the worst disturbance,
   which sub-grids 1 and 2 already hold for these states (the sweep and the corners hold `fb`);
4. `fusionFb2States` × `sweepAround fb2`, at the worst disturbance, with `fb2` as the fallback;
5. `fusionFbStates` × {worst disturbance, no disturbance, (-1, -1, -1), (1, 1, 1)} × each point of
   `fusionSweep` as the fallback, with `fusionNoProp` as the proposal. Lean's `ValidDisturbance`
   has no lower bound, so (-1, -1, -1) is valid; (1, 1, 1) is strictly inside the envelope bound.
6. {worst disturbance, no disturbance} with each state's proposal from `fusionFbProps` in place of
   `fusionNoProp`, without `fb` at `fusionRoomy`, which sub-grid 3 already holds with the zero
   action at both disturbances; then the same for each state after `fusionRoomy` with its
   proposal from `fusionFbCertProps`.
The fallback is part of the input, so the first four are disjoint. The fifth and sixth hold no
`fb2`. The fifth proposes only `fusionNoProp`, which neither the first three nor the sixth propose.
The sixth's states other than `fusionRoomy` are in none of the first three, and at `fusionRoomy` it
leaves out `fb`; at every other state its two proposals differ. So all six are disjoint. -/
def fusionGrid (emit : Json → IO Unit) : IO Unit := do
  let dW := worstDisturbance p
  for ip in fusionIps do
    for g in fusionGs do
      for b in fusionBs do
        for q in fusionQs do
          for u in fusionSweep do
            emit (fusionRecord (fusionState ip g b q) u fb dW)
  for u in (fusionCorners ++ fusionSweep).eraseDups do
    emit (fusionRecord fusionRoomy u fb dW)
  let edgeStates := ([-1, 0, 1].flatMap fun g => [-1, 0, 1].flatMap fun b =>
    [-1, 0, 1].map fun q => fusionState 100 g b q) ++ [fusionRoomy]
  for s in edgeStates do
    for u in [fb, ({ dFuel := 0, dHeat := 0, dIp := 0 } : ToraxActuator)] do
      for d in fusionDists do
        unless u == fb && d == dW do
          emit (fusionRecord s u fb d)
  for s in fusionFb2States do
    for u in sweepAround fb2 do
      emit (fusionRecord s u fb2 dW)
  for s in fusionFbStates do
    for d in [dW, ({ dNe := 0, dWTh := 0, dQ0 := 0 } : ToraxDisturbance),
              ({ dNe := -1, dWTh := -1, dQ0 := -1 } : ToraxDisturbance),
              ({ dNe := 1, dWTh := 1, dQ0 := 1 } : ToraxDisturbance)] do
      for f in fusionSweep do
        emit (fusionRecord s fusionNoProp f d)
  for (s, u) in fusionFbStates.zip fusionFbProps do
    for d in [dW, ({ dNe := 0, dWTh := 0, dQ0 := 0 } : ToraxDisturbance)] do
      for f in fusionSweep do
        unless s == fusionRoomy && f == fb do
          emit (fusionRecord s u f d)
  for (s, u) in fusionFbStates.tail.zip fusionFbCertProps do
    for d in [dW, ({ dNe := 0, dWTh := 0, dQ0 := 0 } : ToraxDisturbance)] do
      for f in fusionSweep do
        emit (fusionRecord s u f d)
end Fusion01

end DiffExport

def main : IO Unit := do
  let out ← IO.getStdout
  let emit : Json → IO Unit := fun j => out.putStrLn j.compress
  DiffExport.fusionGrid emit
