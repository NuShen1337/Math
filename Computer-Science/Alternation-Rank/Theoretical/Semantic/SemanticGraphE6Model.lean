import Theoretical.Semantic.SemanticGraphModel
import Mathlib.Data.Nat.Log

/-! Tag-parity forcing gadget definitions for E6 (`MinCertGraph` `Σ₃ᴾ`-hardness). -/

namespace NPOracle.SemanticGraph.E6

open ThresholdEncoding ActualRankEncoding CertificateVerifier

/-- Pad the existential block length `n₀` to a power of two `n = 2 ^ l ≥ 2`. -/
def logPad (n₀ : Nat) : Nat := max 1 (Nat.clog 2 n₀)

def padN (n₀ : Nat) : Nat := 2 ^ logPad n₀

/-- Tag `T = (s, X', Y, J, u)` layout inside the query sequence. -/
def tagLen (n₀ m₀ : Nat) : Nat := 1 + padN n₀ + m₀ + logPad n₀ + 1

def sIdx : Nat := 0
def xIdx (i : Nat) : Nat := 1 + i
def yIdx (n₀ j : Nat) : Nat := 1 + padN n₀ + j
def jIdx (n₀ m₀ r : Nat) : Nat := 1 + padN n₀ + m₀ + r
def uIdx (n₀ m₀ : Nat) : Nat := 1 + padN n₀ + m₀ + logPad n₀
def mIdx (n₀ m₀ : Nat) : Nat := tagLen n₀ m₀
def dIdx (n₀ m₀ i : Nat) (b : Bool) : Nat := tagLen n₀ m₀ + 1 + 2 * i + b.toNat
def guardIdx (n₀ m₀ : Nat) : Nat := tagLen n₀ m₀ + 1 + 2 * padN n₀
def targetIdx (n₀ m₀ : Nat) : Nat := guardIdx n₀ m₀ + 1
def totalQueries (n₀ m₀ : Nat) : Nat := targetIdx n₀ m₀ + 1

/-- Exact parity of the first `k` bits of a Boolean vector. -/
def parityPrefix {arity : Nat} (k : Nat) (hk : k ≤ arity) (v : Transcript arity) : Bool :=
  (List.finRange k).foldl (fun acc i => Bool.xor acc (v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)) false

/-- Linear-size XOR-chain gate formula computing parity of the first `k` input wires
in a circuit with `arity` inputs (`k ≤ arity`). Gate `g < k` computes `XOR` of wire
`arity + g - 1` (or `false` for `g = 0`) and input wire `g`. -/
def parityGate {arity : Nat} (k : Nat) (hk : k ≤ arity) (g : Fin k) :
    UnboundedFormula (Fin (arity + g.val)) :=
  match g with
  | ⟨0, _⟩ => .input ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt g.isLt) (Nat.le_trans hk (Nat.le_add_right _ _))⟩
  | ⟨g' + 1, hg⟩ =>
    UnboundedFormula.xor
      (.input ⟨arity + g', Nat.add_lt_add_left (Nat.lt_succ_self g') arity⟩)
      (.input ⟨g' + 1, Nat.lt_of_lt_of_le hg (Nat.le_trans hk (Nat.le_add_right _ _))⟩)

/-- Guard formula `H(T, m, D) = [D = 0] ∨ [D = C(T)]`.
For `s = true`, `C(T)` sets `D_{i, b} = [J = i]`.
For `s = false`, `C(T)` sets `D_{i, b} = [b = !X'_i]`. -/
def matchJFormula (n₀ m₀ r₀ i : Nat) : UnboundedFormula (Fin (guardIdx n₀ m₀ + r₀)) :=
  let l := logPad n₀
  .all fun r : Fin l =>
    let wire : UnboundedFormula (Fin (guardIdx n₀ m₀ + r₀)) :=
      .input ⟨jIdx n₀ m₀ r.val, by simp [guardIdx, tagLen, jIdx]; omega⟩
    if binaryTranscript l i r then wire else .neg wire

def patternFormula (n₀ m₀ r₀ : Nat) (i : Fin (padN n₀)) (b : Bool) :
    UnboundedFormula (Fin (guardIdx n₀ m₀ + r₀)) :=
  let sWire : UnboundedFormula (Fin (guardIdx n₀ m₀ + r₀)) :=
    .input ⟨sIdx, by simp [guardIdx, tagLen, sIdx]⟩
  let xWire : UnboundedFormula (Fin (guardIdx n₀ m₀ + r₀)) :=
    .input ⟨xIdx i.val, by simp [guardIdx, tagLen, xIdx]; omega⟩
  let forced := matchJFormula n₀ m₀ r₀ i.val
  let normal := if b then .neg xWire else xWire
  UnboundedFormula.select sWire forced normal

def dataZeroFormula (n₀ m₀ arity : Nat) (h : guardIdx n₀ m₀ ≤ arity) :
    UnboundedFormula (Fin arity) :=
  .all fun i : Fin (padN n₀) =>
    .both
      (.neg (.input ⟨dIdx n₀ m₀ i.val false, by simp [guardIdx, dIdx] at h ⊢; omega⟩))
      (.neg (.input ⟨dIdx n₀ m₀ i.val true, by simp [guardIdx, dIdx] at h ⊢; omega⟩))

def guardFormula (n₀ m₀ r₀ : Nat) : UnboundedFormula (Fin (guardIdx n₀ m₀ + r₀)) :=
  let dZero := dataZeroFormula n₀ m₀ (guardIdx n₀ m₀ + r₀) (Nat.le_add_right _ _)
  let dEqC : UnboundedFormula (Fin (guardIdx n₀ m₀ + r₀)) :=
    .all fun i : Fin (padN n₀) =>
      .both
        (.agree
          (.input ⟨dIdx n₀ m₀ i.val false, by simp [guardIdx, dIdx]; omega⟩)
          (patternFormula n₀ m₀ r₀ i false))
        (.agree
          (.input ⟨dIdx n₀ m₀ i.val true, by simp [guardIdx, dIdx]; omega⟩)
          (patternFormula n₀ m₀ r₀ i true))
  dZero.either dEqC

/-- Wire map placing `(X, Y, Z)` of `φ` into `(X'|_{<n₀}, Y, witness)` of the target circuit. -/
def phiRoute (n₀ m₀ r₀ : Nat) (a : Fin (n₀ + (m₀ + r₀))) :
    Fin (targetIdx n₀ m₀ + r₀ + tagLen n₀ m₀) :=
  if h1 : a.val < n₀ then
    ⟨xIdx a.val, by
      have hn : n₀ ≤ padN n₀ := Nat.le_pow_clog (by decide) n₀ |>.trans
        (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
      simp [targetIdx, guardIdx, tagLen, xIdx]; omega⟩
  else if h2 : a.val < n₀ + m₀ then
    ⟨yIdx n₀ (a.val - n₀), by simp [targetIdx, guardIdx, tagLen, yIdx]; omega⟩
  else
    ⟨targetIdx n₀ m₀ + (a.val - (n₀ + m₀)), by omega⟩

/-- Target verifier circuit `V_t(T, m, D, H; Z)` with `tagLen n₀ m₀` XOR-chain parity gates
followed by one combining gate for `f_t`. -/
def targetCircuit {n₀ m₀ r₀ : Nat} (φ : UnboundedFormula (Fin (n₀ + (m₀ + r₀)))) :
    BooleanCircuit (targetIdx n₀ m₀ + r₀) :=
  let arity := targetIdx n₀ m₀ + r₀
  let k := tagLen n₀ m₀
  let hk : k ≤ arity := by simp [arity, k, targetIdx, guardIdx]; omega
  { gateCount := k + 1
    output := ⟨arity + k, by omega⟩
    gate := fun g =>
      if hg : g.val < k then
        parityGate k hk ⟨g.val, hg⟩
      else
        have hgeq : g.val = k := by omega
        let hWire : UnboundedFormula (Fin (arity + k)) :=
          .input ⟨guardIdx n₀ m₀, by simp [arity, targetIdx]; omega⟩
        let mWire : UnboundedFormula (Fin (arity + k)) :=
          .input ⟨mIdx n₀ m₀, by simp [arity, targetIdx, guardIdx, mIdx]; omega⟩
        let sWire : UnboundedFormula (Fin (arity + k)) :=
          .input ⟨sIdx, by simp [arity, targetIdx, guardIdx, tagLen, sIdx]⟩
        let dZero : UnboundedFormula (Fin (arity + k)) :=
          dataZeroFormula n₀ m₀ (arity + k) (by simp [arity, targetIdx]; omega)
        let phi : UnboundedFormula (Fin (arity + k)) :=
          φ.renameInputs (phiRoute n₀ m₀ r₀)
        let parWire : UnboundedFormula (Fin (arity + k)) :=
          .input ⟨arity + (k - 1), by simp [k, tagLen]⟩
        let mZeroBranch := (UnboundedFormula.neg mWire).both (dZero.either ((UnboundedFormula.neg sWire).both phi))
        let mOneBranch := mWire.both parWire
        let comb := hWire.both (mZeroBranch.either mOneBranch)
        cast (by rw [hgeq]) comb }

/-- Complete E6 `RawSystem` for a `Σ₃`-QBF matrix `φ(X, Y, Z)`. -/
def rawSystem {n₀ m₀ r₀ : Nat} (φ : UnboundedFormula (Fin (n₀ + (m₀ + r₀)))) : RawSystem where
  q := totalQueries n₀ m₀
  witnessBits := r₀
  verify i :=
    if h1 : i.val = guardIdx n₀ m₀ then
      cast (by rw [h1]) (BooleanCircuit.ofFormula (guardFormula n₀ m₀ r₀))
    else if h2 : i.val = targetIdx n₀ m₀ then
      cast (by rw [h2]) (targetCircuit φ)
    else
      BooleanCircuit.constant (i.val + r₀) true

/-- Exact forced sign counts and total budget `K = B_H + B_t + n`. -/
def guardBudget (n₀ : Nat) : Nat := 2 * (3 * padN n₀ + 1 + logPad n₀)

def targetBaseBudget (n₀ m₀ : Nat) : Nat := 2 * tagLen n₀ m₀ + 3

def budget (n₀ m₀ : Nat) : Nat := guardBudget n₀ + targetBaseBudget n₀ m₀ + padN n₀

/-- Whether `j` is one of the `3n + 1 + l` forced dual-sign inputs to the guard `H`. -/
def isGuardDep (n₀ m₀ j : Nat) : Bool :=
  decide (j = sIdx ∨ (1 ≤ j ∧ j < 1 + padN n₀) ∨
    (jIdx n₀ m₀ 0 ≤ j ∧ j < jIdx n₀ m₀ (logPad n₀)) ∨
    (tagLen n₀ m₀ + 1 ≤ j ∧ j < guardIdx n₀ m₀))

/-- Exact budget-`K` witness graph corresponding to a padded assignment `X : Transcript (padN n₀)`. -/
def witnessSigns (n₀ m₀ : Nat) (X : Transcript (padN n₀)) : Signs (totalQueries n₀ m₀) where
  positive i j :=
    if i.val = guardIdx n₀ m₀ then isGuardDep n₀ m₀ j.val
    else if i.val = targetIdx n₀ m₀ then
      decide (j.val < tagLen n₀ m₀ ∨ j.val = mIdx n₀ m₀ ∨ j.val = guardIdx n₀ m₀)
    else false
  negative i j :=
    if i.val = guardIdx n₀ m₀ then isGuardDep n₀ m₀ j.val
    else if i.val = targetIdx n₀ m₀ then
      if j.val < tagLen n₀ m₀ ∨ j.val = mIdx n₀ m₀ then true
      else if hj : tagLen n₀ m₀ + 1 ≤ j.val ∧ j.val < guardIdx n₀ m₀ then
        let off := j.val - (tagLen n₀ m₀ + 1)
        let idx : Fin (padN n₀) := ⟨off / 2, by simp [off, guardIdx] at hj ⊢; omega⟩
        decide (off % 2 = (X idx).toNat)
      else false
    else false

/-- Semantic pattern `C(T)` on `Fin (padN n₀) × Bool`. -/
def patternBit {n₀ : Nat} (s : Bool) (X' : Transcript (padN n₀))
    (J : Transcript (logPad n₀)) (i : Fin (padN n₀)) (b : Bool) : Bool :=
  if s then decide (binaryValue J = i.val) else decide (b = !X' i)

end NPOracle.SemanticGraph.E6
