import Theoretical.Quantum.QuantumCompileModel

open scoped BigOperators

namespace NPOracle.QuantumQuery.GateCompile

open GateCircuit
open OracleDiagonal.QuantumOracleCircuit (Layout)

section DeutschUpper

/-- Number of parallel Deutsch pairs needed for exact `OP_a`. -/
def deutschPairs (a : Nat) : Nat := (a + 1) / 2

/-- Total wires of the concrete Deutsch-pair gate circuit for `OP_a` with `d`-bit addresses. -/
def deutschWires (a d : Nat) : Nat := deutschPairs a * (d + 2) + 1

private def dAddr (a d : Nat) (j : Fin (deutschPairs a)) (b : Fin d) : Fin (deutschWires a d) :=
  ⟨(finProdFinEquiv (j, b)).val, by
    have h := (finProdFinEquiv (j, b)).isLt
    unfold deutschWires; nlinarith⟩

private def dTgt (a d : Nat) (j : Fin (deutschPairs a)) : Fin (deutschWires a d) :=
  ⟨deutschPairs a * d + j.val, by
    have h := j.isLt; unfold deutschWires; nlinarith⟩

private def dCtrl (a d : Nat) (j : Fin (deutschPairs a)) : Fin (deutschWires a d) :=
  ⟨deutschPairs a * d + deutschPairs a + j.val, by
    have h := j.isLt; unfold deutschWires; nlinarith⟩

private def dOut (a d : Nat) : Fin (deutschWires a d) :=
  ⟨deutschPairs a * d + deutschPairs a + deutschPairs a, by
    unfold deutschWires; nlinarith⟩

private theorem dCtrl_ne_dAddr (a d : Nat) (j : Fin (deutschPairs a)) (b : Fin d) :
    dCtrl a d j ≠ dAddr a d j b := by
  intro h; have hv := congrArg Fin.val h; dsimp [dCtrl, dAddr] at hv
  have := (finProdFinEquiv (j, b)).isLt; omega

private theorem dCtrl_ne_dOut (a d : Nat) (j : Fin (deutschPairs a)) :
    dCtrl a d j ≠ dOut a d := by
  intro h; have hv := congrArg Fin.val h; dsimp [dCtrl, dOut] at hv
  have := j.isLt; omega

/-- Reversible `{X, CNOT}` address preparation mapping `|c_j⟩|0^d⟩` to
`|c_j⟩|2j + 1 + c_j⟩` across all `m = ⌈a/2⌉` Deutsch pairs. -/
def deutschPairAddrGates (a d : Nat) : List (Call elementaryLib (deutschWires a d)) :=
  (List.finRange (deutschPairs a)).flatMap fun j =>
    let u := binaryTranscript d (2 * j.val + 1)
    let v := binaryTranscript d (2 * j.val + 2)
    setConstBits (dAddr a d j) u ++
      (List.finRange d).filterMap fun b =>
        if u b != v b then some (mkCNOT (dCtrl a d j) (dAddr a d j b) (dCtrl_ne_dAddr a d j b))
        else none

/-- Explicit exact 1-batch `⌈a/2⌉`-query gate program over `elementaryLib` solving `OP_a`
using only `X`, `H`, and `CNOT` gates. -/
def deutschProgram (a d : Nat) :
    GateQueryProgram elementaryLib (Fin (a + 2)) (deutschWires a d) :=
  let m := deutschPairs a
  let w := deutschWires a d
  let initPairs : List (Call elementaryLib w) :=
    (List.finRange m).flatMap fun j => [mkH (dCtrl a d j), mkX (dTgt a d j), mkH (dTgt a d j)]
  let addrPrep := deutschPairAddrGates a d
  let finishPairs : List (Call elementaryLib w) :=
    (List.finRange m).flatMap fun j => [mkH (dCtrl a d j), mkH (dTgt a d j), mkX (dTgt a d j)]
  let paritySum : List (Call elementaryLib w) :=
    (List.finRange m).map fun j => mkCNOT (dCtrl a d j) (dOut a d) (dCtrl_ne_dOut a d j)
  let stage : GateStage elementaryLib (Fin (a + 2)) w :=
    { layout := ⟨m, d, by dsimp [w, m, deutschWires]; nlinarith, Equiv.refl _⟩
      decode := binaryCutDecode a d
      gates := addrPrep.reverse ++ finishPairs ++ paritySum }
  { input := fun _ => false
    prepare := initPairs ++ addrPrep
    stages := [stage]
    output := some (dOut a d) }

end DeutschUpper

section ClassicalUpper

/-- Prefix sum of batch widths `∑_{u < t} width u`. -/
def widthOffset (width : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => widthOffset width t + width t

/-- Maximum batch width among `u < r`. -/
def maxWidthPrefix (width : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => max (maxWidthPrefix width t) (width t)

/-- A deterministic adaptive `r`-round bit-query specification over `Fin (a + 2)`. -/
structure ClassicalSchedule (a : Nat) (width : Nat → Nat) (r : Nat) where
  ask : (t : Fin r) → ((u : {u : Fin r // u < t}) → Fin (width u.val.val) → Bool) →
    Fin (width t.val) → Fin (a + 2)
  output : ((t : Fin r) → Fin (width t.val) → Bool) → Bool

/-- Total wires used by `compileClassicalSchedule`:
`M` response-history wires, `W * d` shared address scratch wires,
`M` shared `mcx` ancilla wires, and `1` output wire. -/
def classicalWires (width : Nat → Nat) (r d : Nat) : Nat :=
  2 * widthOffset width r + maxWidthPrefix width r * d + 1

private def cHist {width : Nat → Nat} {r d : Nat} (i : Nat) (hi : i < widthOffset width r) :
    Fin (classicalWires width r d) :=
  ⟨i, by unfold classicalWires; omega⟩

private def cAddr {width : Nat → Nat} {r d : Nat} (i : Nat) (hi : i < maxWidthPrefix width r * d) :
    Fin (classicalWires width r d) :=
  ⟨widthOffset width r + i, by unfold classicalWires; omega⟩

private def cAnc {width : Nat → Nat} {r d : Nat} : List (Fin (classicalWires width r d)) :=
  List.ofFn fun i : Fin (widthOffset width r) =>
    ⟨widthOffset width r + maxWidthPrefix width r * d + i.val, by
      have := i.isLt; unfold classicalWires; omega⟩

private def cOut {width : Nat → Nat} {r d : Nat} : Fin (classicalWires width r d) :=
  ⟨2 * widthOffset width r + maxWidthPrefix width r * d, by unfold classicalWires; omega⟩

private theorem widthOffset_mono (width : Nat → Nat) {s t : Nat} (h : s ≤ t) :
    widthOffset width s ≤ widthOffset width t := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => simp [widthOffset]; omega

private theorem le_maxWidthPrefix (width : Nat → Nat) {t r : Nat} (h : t < r) :
    width t ≤ maxWidthPrefix width r := by
  induction r with
  | zero => omega
  | succ r ih =>
    simp only [maxWidthPrefix]
    by_cases ht : t = r
    · subst ht; exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

/-- Unpack a flat prefix of history bits into the structured past-response table. -/
def unpackPast (width : Nat → Nat) {r : Nat} (t : Fin r) (bits : Bits (widthOffset width t.val)) :
    (u : {u : Fin r // u < t}) → Fin (width u.val.val) → Bool :=
  fun u j =>
    have hu : widthOffset width (u.val.val + 1) ≤ widthOffset width t.val :=
      widthOffset_mono width u.property
    bits ⟨widthOffset width u.val.val + j.val, by simp [widthOffset] at hu; omega⟩

/-- Unpack the full flat response history into the structured table. -/
def unpackHistory (width : Nat → Nat) (r : Nat) (bits : Bits (widthOffset width r)) :
    (t : Fin r) → Fin (width t.val) → Bool :=
  fun t j =>
    have ht : widthOffset width (t.val + 1) ≤ widthOffset width r :=
      widthOffset_mono width t.isLt
    bits ⟨widthOffset width t.val + j.val, by simp [widthOffset] at ht; omega⟩

private def roundAddrGates {a r : Nat} {width : Nat → Nat} (S : ClassicalSchedule a width r)
    (d : Nat) (t : Fin r) : List (Call elementaryLib (classicalWires width r d)) :=
  let k := widthOffset width t.val
  have hk : k ≤ widthOffset width r := widthOffset_mono width t.isLt.le
  let inp : Fin k → Fin (classicalWires width r d) := fun i =>
    cHist i.val (lt_of_lt_of_le i.isLt hk)
  let wt := width t.val
  have hwt : wt ≤ maxWidthPrefix width r := le_maxWidthPrefix width t.isLt
  let out : Fin (wt * d) → Fin (classicalWires width r d) := fun flat =>
    cAddr flat.val (lt_of_lt_of_le flat.isLt (Nat.mul_le_mul_right d hwt))
  let fn : Bits k → Bits (wt * d) := fun bits flat =>
    let pair := finProdFinEquiv.symm flat
    binaryTranscript d (S.ask t (unpackPast width t bits) pair.1).val pair.2
  lookupGates inp out cAnc fn

private def finalOutGates {a r : Nat} {width : Nat → Nat} (S : ClassicalSchedule a width r)
    (d : Nat) : List (Call elementaryLib (classicalWires width r d)) :=
  let inp : Fin (widthOffset width r) → Fin (classicalWires width r d) := fun i => cHist i.val i.isLt
  truthTableGates inp cOut cAnc (fun bits => S.output (unpackHistory width r bits))

private def roundLayout (width : Nat → Nat) {r : Nat} (d : Nat) (t : Fin r) :
    Layout (classicalWires width r d) :=
  let wt := width t.val
  have hwt : wt ≤ maxWidthPrefix width r := le_maxWidthPrefix width t.isLt
  have hoff : widthOffset width t.val + wt ≤ widthOffset width r :=
    widthOffset_mono width t.isLt
  have hfit : wt * d + wt ≤ classicalWires width r d := by
    have : wt * d ≤ maxWidthPrefix width r * d := Nat.mul_le_mul_right d hwt
    unfold classicalWires; omega
  let slots : Fin (wt * d + wt) → Fin (classicalWires width r d) := fun i =>
    if hi : i.val < wt * d then
      cAddr i.val (lt_of_lt_of_le hi (Nat.mul_le_mul_right d hwt))
    else
      cHist (widthOffset width t.val + (i.val - wt * d)) (by omega)
  ⟨wt, d, hfit, placePerm slots⟩

/-- Compile any deterministic adaptive `r`-round schedule `S` into a concrete reversible
gate program over `elementaryLib` (using only `X`, `CNOT`, `CCNOT` gates). -/
def compileClassicalSchedule {a r : Nat} {width : Nat → Nat} (S : ClassicalSchedule a width r)
    (d : Nat) : GateQueryProgram elementaryLib (Fin (a + 2)) (classicalWires width r d) :=
  match r, S with
  | 0, S =>
    { input := fun _ => false
      prepare := finalOutGates S d
      stages := []
      output := some cOut }
  | r' + 1, S =>
    let stages : List (GateStage elementaryLib (Fin (a + 2)) (classicalWires width (r' + 1) d)) :=
      List.ofFn fun t : Fin (r' + 1) =>
        let pre := roundAddrGates S d t
        let next :=
          if ht : t.val + 1 < r' + 1 then roundAddrGates S d ⟨t.val + 1, ht⟩
          else finalOutGates S d
        { layout := roundLayout width d t
          decode := binaryCutDecode a d
          gates := pre.reverse ++ next }
    { input := fun _ => false
      prepare := roundAddrGates S d ⟨0, Nat.zero_lt_succ r'⟩
      stages := stages
      output := some cOut }

/-- Residual interval capacity `∏_{t ≤ u < r} (width u + 1)`. -/
def residualCapacity (width : Nat → Nat) (r t : Nat) : Nat :=
  ∏ u ∈ Finset.Ico t r, (width u + 1)

/-- Number of `true` entries in a finite Boolean vector. -/
def countTrue {k : Nat} (v : Fin k → Bool) : Nat :=
  (List.ofFn v).count true

/-- Lower endpoint of the active rank interval after `t` rounds of interval search. -/
def searchLower (width : Nat → Nat) {r : Nat} (t : Nat)
    (h : (u : Fin r) → Fin (width u.val) → Bool) : Nat :=
  ∑ u ∈ Finset.univ.filter (fun u : Fin r => u.val < t),
    residualCapacity width r (u.val + 1) * countTrue (h u)

/-- Classical `r`-round parallel interval search schedule for `OP_a`. -/
def intervalSchedule (a : Nat) (width : Nat → Nat) (r : Nat) : ClassicalSchedule a width r where
  ask t past j :=
    let ext : (u : Fin r) → Fin (width u.val) → Bool := fun u =>
      if hu : u < t then past ⟨u, hu⟩ else fun _ => false
    ⟨min (a + 1) (searchLower width t.val ext + residualCapacity width r (t.val + 1) * (j.val + 1)),
      Nat.lt_succ_of_le (min_le_left ..)⟩
  output h := searchLower width r h % 2 == 1

/-- Compiled classical `r`-round interval search gate circuit over `elementaryLib`. -/
def intervalGateProgram (a : Nat) (width : Nat → Nat) (r d : Nat) :
    GateQueryProgram elementaryLib (Fin (a + 2)) (classicalWires width r d) :=
  compileClassicalSchedule (intervalSchedule a width r) d

end ClassicalUpper

end NPOracle.QuantumQuery.GateCompile
