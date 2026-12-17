import Lean
import FormalSafeguardedAI.SimplexShield
-- Public subset: cut down from the private repository's file of the same path.
-- Kept, its code unchanged: the gsai-01 section. Removed: the sections of cases that are not in
-- this tree, with the imports and the calls in `main` that went with them, and one helper that
-- only they used. The comments are rewritten to describe the code that is here.

/-!
# The gsai-01 differential grid

`lake env lean --run tools/DiffExportGsaiFusion.lean` writes one JSON object per line to stdout, as
`tools/DiffExport.lean` does, for gsai-01. `tools/variants/DiffExportVariants.lean` reads the
output: the (state, proposal) pairs of its `standardWorld` records go into that tool's grid. The
Lean module under `legacy/` is imported unchanged.

Under a record's `lean` key, every value but four is the value of a case definition, named in a
comment beside its field: a definition applied to the record's inputs or to another definition's
result, or the Bool of a case Prop through its `Decidable` instance. The four are `theorem_pre`,
the hypotheses of the case's one-step theorem, decided and joined (see `gsai01Record`);
`decision`, a string for `prop_certified`; and `b_curr` and `b_next`, the `"n/1"` strings of
`barrier` at the state and at the next state. Every world parameter, fallback and disturbance is in
the record. A `#eval`, `#check` or `#print` here would print to stdout before `main` runs and make
the output malformed, so there is none.

The grid, and the axes it holds, are documented where it is built: `gsai01Grid`.

Records come out in a fixed order and nothing depends on time or hashing, so two runs print the
same bytes. No input repeats. Not imported by `tools/AxiomReport.lean`; `tools/` holds no library
module.
-/

open Lean (Json toJson)

namespace DiffExportGsaiFusion

/-- `lo, lo + 1, ..., hi`. -/
def intsFrom (lo hi : Int) : List Int :=
  (List.range (hi - lo + 1).toNat).map (fun (i : Nat) => lo + (i : Int))

/-- The decision string of a record: the proposal passes only if the gate passes it. -/
def decisionJ (passed : Bool) : Json :=
  Json.str (if passed then "CERTIFIED_PASS_THROUGH" else "FALLBACK_OVERRIDE")

/-- A rational, as `"n/d"` in lowest terms with `d ≥ 1` (`d` must be positive). -/
def fracJ (n : Int) (d : Nat) : Json :=
  let g := Nat.gcd n.natAbs d
  Json.str s!"{n / (g : Int)}/{d / g}"

/-! ## gsai-01: `FormalSafeguardedAI.SimplexShield` -/
section Gsai01
open FormalSafeguardedAI.SimplexShield

def gsai01Case : String := "gsai-01-simplex-shield"

def worldJ (w : WorldParams) : Json :=
  Json.mkObj [("b_min", toJson w.bMin), ("u_min", toJson w.uMin), ("u_max", toJson w.uMax),
    ("d_worst", toJson w.dWorst), ("alpha_num", toJson w.alphaNum), ("alpha_den", toJson w.alphaDen)]

/-- `theorem_pre` is the hypotheses of `simplex_step_safe`, the one-step theorem about the
gate: `Safe w x`, `alphaNum ≤ alphaDen`, `0 < alphaDen`, `d ≤ dWorst` and the fallback's
certificate. `b_curr` and `b_next` give the barriers as `"n/1"` strings (`fracJ`). -/
def gsai01Record (w : WorldParams) (x uProp uFb d : Int) : Json :=
  let propCert := certificateValid w x uProp
  let fbCert := certificateValid w x uFb
  let uExec := simplexGate w x uProp uFb
  let xNext := step x uExec d
  Json.mkObj [
    ("case", Json.str gsai01Case),
    ("input", Json.mkObj [("world", worldJ w), ("x", toJson x), ("u_prop", toJson uProp),
      ("u_fallback", toJson uFb), ("d_actual", toJson d)]),
    ("lean", Json.mkObj [
      ("theorem_pre", toJson (decide (Safe w x) && decide (w.alphaNum ≤ w.alphaDen) &&
        decide (0 < w.alphaDen) && decide (d ≤ w.dWorst) && fbCert)),
      ("state_safe", toJson (decide (Safe w x))),                             -- Safe
      ("barrier", toJson (barrier w x)),                                      -- barrier
      ("prop_certified", toJson propCert),                                    -- certificateValid
      ("fallback_certified", toJson fbCert),                                  -- certificateValid
      ("decision", decisionJ propCert),
      ("u_exec", toJson uExec),                                               -- simplexGate
      ("x_next", toJson xNext),                                               -- step
      ("b_curr", fracJ (barrier w x) 1),                                      -- barrier
      ("b_next", fracJ (barrier w xNext) 1)])]                                -- barrier of step

/-- A world with another barrier floor, an asymmetric box, `alpha = 1/3` and `dWorst = 3`. -/
def asymWorld : WorldParams :=
  { bMin := 0, uMin := -7, uMax := 13, dWorst := 3, alphaNum := 1, alphaDen := 3 }

/-- Worlds, each with a fallback Lean certifies at every safe state of the grid
(`noViableWorld`'s 4 only from barrier 2 up): the standard world (fallback 5);
`alphaNum = alphaDen` and `alphaNum = 0`; `alphaDen = 1`, one above the `0 < alphaDen` bound;
`noViableWorld` (`uMax = 4`); `dWorst = 0`, with fallback 0; and `asymWorld` (fallback 3). -/
def gsai01Worlds : List (WorldParams × Int) :=
  [ (standardWorld, 5), ({ standardWorld with alphaNum := 2 }, 5), ({ standardWorld with alphaNum := 0 }, 5),
    ({ standardWorld with alphaNum := 1, alphaDen := 1 }, 5), (noViableWorld, 4),
    ({ standardWorld with dWorst := 0 }, 0), (asymWorld, 3) ]

/-- The edge worlds, each with a fallback: `oversizedAlphaWorld` (`alphaNum = alphaDen + 1`);
`alphaNum = -1`, which Lean covers (fallback 20, certified up to barrier 30); `zeroAlphaDenWorld`
(`alphaDen = 0`); `alphaDen = alphaNum = -1`; `dWorst = -1`, which Lean covers; `uMin > uMax`,
where no action is admissible; and `uMin = uMax`. -/
def gsai01EdgeWorlds : List (WorldParams × Int) :=
  [ (oversizedAlphaWorld, 5), ({ standardWorld with alphaNum := -1 }, 20), (zeroAlphaDenWorld, 5),
    ({ standardWorld with alphaNum := -1, alphaDen := -1 }, 5), ({ standardWorld with dWorst := -1 }, 5),
    ({ standardWorld with uMin := 5, uMax := 4 }, 5), ({ standardWorld with uMin := 5, uMax := 5 }, 5) ]

/-- Barrier values of the current state: -1, 0 and +1 around `Safe`, and states further in. -/
def gsai01Barriers : List Int := [-1, 0, 1, 2, 7, 20]

/-- Four sub-grids, in this order:
1. each world of `gsai01Worlds` with its fallback, states at `gsai01Barriers`, every proposal from
   `uMin - 1` to `uMax + 1`, at `d = dWorst`. At most states the certificate's threshold lies
   inside that sweep, so the gate both passes and falls back, and every box edge is at -1, 0 and +1;
2. each world of `gsai01EdgeWorlds` with its fallback, the same states, proposals at the box edges,
   0 and the fallback, at `d = dWorst`;
3. the standard world and `asymWorld`, states at barriers 0, 1, 7 and 20, every fallback from
   `uMin - 1` to `uMax + 1` other than the world's own, with a proposal outside the box (`uMax + 1`)
   and with the zero action, at `d = dWorst`;
4. the standard world, `asymWorld`, `dWorst = 0` and `dWorst = -1`, states at barriers -1, 0, 1 and
   20, the fallback and the zero action as proposals, at disturbances -1, 0, `dWorst - 1` and
   `dWorst + 1` (`dWorst` itself is in sub-grids 1 and 2). Lean's `d ≤ dWorst` has no lower bound.
Sub-grids 1 and 2 hold different worlds. Sub-grid 3's fallbacks differ from sub-grid 1's in its
worlds, and sub-grid 4's disturbances from theirs, so no input repeats. -/
def gsai01Grid (emit : Json → IO Unit) : IO Unit := do
  for (w, fb) in gsai01Worlds do
    for b in gsai01Barriers do
      for u in intsFrom (w.uMin - 1) (w.uMax + 1) do
        emit (gsai01Record w (w.bMin + b) u fb w.dWorst)
  for (w, fb) in gsai01EdgeWorlds do
    for b in gsai01Barriers do
      for u in [w.uMin - 1, w.uMin, 0, fb, w.uMax, w.uMax + 1].eraseDups do
        emit (gsai01Record w (w.bMin + b) u fb w.dWorst)
  for (w, fb) in [(standardWorld, (5 : Int)), (asymWorld, 3)] do
    for b in ([0, 1, 7, 20] : List Int) do
      for f in intsFrom (w.uMin - 1) (w.uMax + 1) do
        unless f == fb do
          for u in [w.uMax + 1, 0] do
            emit (gsai01Record w (w.bMin + b) u f w.dWorst)
  for (w, fb) in [(standardWorld, (5 : Int)), (asymWorld, 3), ({ standardWorld with dWorst := 0 }, 0),
                  ({ standardWorld with dWorst := -1 }, 5)] do
    for b in ([-1, 0, 1, 20] : List Int) do
      for u in [fb, 0].eraseDups do
        for d in ([-1, 0, w.dWorst - 1, w.dWorst + 1] : List Int).eraseDups do
          unless d == w.dWorst do
            emit (gsai01Record w (w.bMin + b) u fb d)
end Gsai01

end DiffExportGsaiFusion

def main : IO Unit := do
  let out ← IO.getStdout
  let emit : Json → IO Unit := fun j => out.putStrLn j.compress
  DiffExportGsaiFusion.gsai01Grid emit
