import Theoretical.Games.GameComplexityG1Model
import Theoretical.Rank.ActualRankEncodingModel
import Mathlib.Data.Nat.Log

/-! Definitions for G3: semantic dependency-probe wrapper `F*` (single-node
output and `μ`-preserving outer-output variants), explicit witness graph `H₀`,
separation property, the 3-bit single-node counterexample, `MinRankInstance`
encoding, and polynomial-size `BooleanCircuit` probe compilers (§16, G.4). -/

namespace NPOracle.GameComplexity

open ThresholdEncoding ActualRankEncoding RawSATBatch SATQueryCertificate CertificateVerifier

/-- Mode-tag bit width `h = max(1, ⌈log₂(2 q² + 1)⌉)`. -/
def probeWidth (q : Nat) : Nat :=
  max 1 (Nat.clog 2 (2 * q * q + 1))

/-- Unique nonzero probe mode assigned to directed signed edge `(j, i, isPos)` with `j < i < q`. -/
def probeMode (q i j : Nat) (isPos : Bool) : Nat :=
  1 + 2 * (i * q + j) + if isPos then 1 else 0

/-- Core local predicate of the semantic dependency-probe wrapper at mode `m`. -/
def probeCore {q : Nat} (G : SignedDAG q) (i : Fin q) (m : Nat) (core : History i) : Prop :=
  (∀ j : Fin i.val, G.pos i j → m = probeMode q i.val j.val true → core j = true) ∧
  (∀ j : Fin i.val, G.neg i j → m = probeMode q i.val j.val false → core j = false)

/-- Mode prefix extracted from any transcript of length `probeWidth q + k`. -/
def probeModeBits {q k : Nat} (v : Transcript (probeWidth q + k)) : Transcript (probeWidth q) :=
  fun t => v ⟨t.val, by omega⟩

/-- Core slice extracted from a transcript of length `probeWidth q + q`. -/
def probeCoreBitsNoLast {q : Nat} (v : Transcript (probeWidth q + q)) : Transcript q :=
  fun i => v ⟨probeWidth q + i.val, by omega⟩

/-- Core slice extracted from a transcript of length `probeWidth q + q + 1`. -/
def probeCoreBits {q : Nat} (v : Transcript (probeWidth q + q + 1)) : Transcript q :=
  fun i => v ⟨probeWidth q + i.val, by omega⟩

/-- Probe system without the final output node (`h + q` queries). -/
def probeSystemNoLast {q : Nat} (G : SignedDAG q) : System (probeWidth q + q) :=
  fun k p =>
    if hk : k.val < probeWidth q then True
    else
      let h := probeWidth q
      let i : Fin q := ⟨k.val - h, by omega⟩
      let m := binaryValue (fun t : Fin h => p ⟨t.val, by omega⟩)
      probeCore G i m (fun j : Fin i.val => p ⟨h + j.val, by have := j.isLt; dsimp [i] at this; omega⟩)

/-- Full single-node probe system `F*` (`h + q + 1` queries), with `f_t(m, v) = [m = 0] ∧ g(v)`. -/
def probeSystem {q : Nat} (G : SignedDAG q) (g : Transcript q → Bool) :
    System (probeWidth q + q + 1) :=
  fun k p =>
    let h := probeWidth q
    if hk : k.val < h + q then
      probeSystemNoLast G ⟨k.val, hk⟩ (fun t => p ⟨t.val, by have := t.isLt; dsimp at this; omega⟩)
    else
      (∀ t : Fin h, p ⟨t.val, by omega⟩ = false) ∧
      g (fun i : Fin q => p ⟨h + i.val, by omega⟩) = true

/-- Output function reading the final query bit. -/
def lastNodeOutput {n : Nat} (v : Transcript (n + 1)) : Bool :=
  v (Fin.last n)

/-- Outer output `[m = 0] ∧ g(v)` for the non-single-node `μ`-preserving wrapper. -/
def probeOuterOutput {q : Nat} (g : Transcript q → Bool) (v : Transcript (probeWidth q + q)) : Bool :=
  (List.finRange (probeWidth q)).all (fun t => !v ⟨t.val, by omega⟩) && g (probeCoreBitsNoLast v)

/-- Explicit witness graph `H₀` (without final node): no mode–mode edges, dual-signed
mode → core edges, and `G` on core–core pairs. -/
def probeWitnessGraphNoLast {q : Nat} (G : SignedDAG q) : SignedDAG (probeWidth q + q) where
  pos i j :=
    let h := probeWidth q
    if hi : i.val < h then False
    else if hj : j.val < h then True
    else G.pos ⟨i.val - h, by omega⟩ ⟨j.val - h, by have := j.isLt; dsimp; omega⟩
  neg i j :=
    let h := probeWidth q
    if hi : i.val < h then False
    else if hj : j.val < h then True
    else G.neg ⟨i.val - h, by omega⟩ ⟨j.val - h, by have := j.isLt; dsimp; omega⟩

/-- Explicit witness graph `H₀` for `F*`: extends `probeWitnessGraphNoLast` with
dual-signed edges from all mode and core nodes into the final node `t`. -/
def probeWitnessGraph {q : Nat} (G : SignedDAG q) : SignedDAG (probeWidth q + q + 1) where
  pos i j :=
    let h := probeWidth q
    if hi : i.val < h + q then (probeWitnessGraphNoLast G).pos ⟨i.val, hi⟩ j else True
  neg i j :=
    let h := probeWidth q
    if hi : i.val < h + q then (probeWitnessGraphNoLast G).neg ⟨i.val, hi⟩ j else True

/-- Computable Boolean witness signs matching `probeWitnessGraphNoLast`. -/
def probeWitnessSignsNoLast {q : Nat} (G : Signs q) : Signs (probeWidth q + q) where
  positive i j :=
    let h := probeWidth q
    if hi : i.val < h then false
    else if hj : j.val < h then true
    else G.positive ⟨i.val - h, by omega⟩ ⟨j.val - h, by have := j.isLt; dsimp; omega⟩
  negative i j :=
    let h := probeWidth q
    if hi : i.val < h then false
    else if hj : j.val < h then true
    else G.negative ⟨i.val - h, by omega⟩ ⟨j.val - h, by have := j.isLt; dsimp; omega⟩

/-- Computable Boolean witness signs matching `probeWitnessGraph`. -/
def probeWitnessSigns {q : Nat} (G : Signs q) : Signs (probeWidth q + q + 1) where
  positive i j :=
    if hi : i.val < probeWidth q + q then (probeWitnessSignsNoLast G).positive ⟨i.val, hi⟩ j else true
  negative i j :=
    if hi : i.val < probeWidth q + q then (probeWitnessSignsNoLast G).negative ⟨i.val, hi⟩ j else true

/-- Separation property ensuring the single-node probe wrapper preserves `μ = A = 2k`:
every `G`-compatible sequence contains at most `k` distinct `g = 1` transcripts. -/
def Separated {q : Nat} (G : SignedDAG q) (g : Transcript q → Bool) (k : Nat) : Prop :=
  IsRank G g (topSystem q) (2 * k) ∧
  ∀ (m : Nat) (v : Fin m → Transcript q),
    TranscriptChain G v → (∀ a, g (v a) = true) → Function.Injective v → m ≤ k

/-- The 3-bit counterexample from §G.4.4: empty graph, `g(v) = (wt(v) = 1 ∨ wt(v) = 2)`. -/
def counterexampleGraph : SignedDAG 3 where
  pos _ _ := False
  neg _ _ := False

def hammingWeight {n : Nat} (v : Transcript n) : Nat :=
  total fun i => if v i then 1 else 0

def counterexampleOutput (v : Transcript 3) : Bool :=
  (hammingWeight v == 1) || (hammingWeight v == 2)

/-! ### Explicit circuit compiler for the probe wrapper -/

/-- Formula testing whether the first `h` input wires equal `binaryTranscript h val`. -/
def modeEqFormula {w : Nat} (h : Nat) (hh : h ≤ w) (val : Nat) : UnboundedFormula (Fin w) :=
  .all fun t : Fin h =>
    if binaryTranscript h val t then .input ⟨t.val, by omega⟩ else .neg (.input ⟨t.val, by omega⟩)

/-- Local circuit for core coordinate `i` in the probe wrapper. -/
def probeCoreFormula {q : Nat} (G : Signs q) (i : Fin q) :
    UnboundedFormula (Fin (probeWidth q + i.val)) :=
  let h := probeWidth q
  .all fun j : Fin i.val =>
    UnboundedFormula.both
      (if G.positive i j then
        UnboundedFormula.either
          (.neg (modeEqFormula h (by omega) (probeMode q i.val j.val true)))
          (.input ⟨h + j.val, by omega⟩)
       else .literal true)
      (if G.negative i j then
        UnboundedFormula.either
          (.neg (modeEqFormula h (by omega) (probeMode q i.val j.val false)))
          (.neg (.input ⟨h + j.val, by omega⟩))
       else .literal true)

/-- Local circuit at coordinate `k : Fin (probeWidth q + q)` of `probeSystemNoLast`. -/
def probeNoLastLocal {q : Nat} (G : Signs q) (k : Fin (probeWidth q + q)) :
    BooleanCircuit k.val :=
  let h := probeWidth q
  if hk : k.val < h then BooleanCircuit.constant k.val true
  else
    BooleanCircuit.ofFormula
      ((probeCoreFormula G ⟨k.val - h, by omega⟩).renameInputs fun t =>
        ⟨t.val, by have := t.isLt; dsimp at this; omega⟩)

/-- Output circuit `[m = 0] ∧ g(core)` of arity `probeWidth q + q`. -/
def probeGatedOutput {q : Nat} (g : BooleanCircuit q) : BooleanCircuit (probeWidth q + q) :=
  let h := probeWidth q
  let B := (GateBank.empty (h + q)).append (fun j : Fin q => ⟨h + j.val, by omega⟩) g
  have hgc : B.gateCount = g.gateCount := Nat.zero_add _
  let outWire : Fin (h + q + B.gateCount) := ⟨h + g.output.val, by have := g.output.isLt; omega⟩
  B.pushOutput <| UnboundedFormula.both (modeEqFormula h (by omega) 0) (.input outWire)

/-- Compile `(G, g, K)` into a full single-node `ActualRankEncoding.Instance`. -/
def compileProbeActual (I : GlobalRankEncoding.Instance) : ActualRankEncoding.Instance where
  queries := probeWidth I.queries + I.queries + 1
  signs := probeWitnessSigns I.signs
  localCircuit k :=
    Fin.lastCases (probeGatedOutput I.outputCircuit) (probeNoLastLocal I.signs) k
  outputCircuit := BooleanCircuit.projection (Fin.last (probeWidth I.queries + I.queries))
  threshold := I.threshold

/-- Compile `(G, g, K)` into a non-single-node `ActualRankEncoding.Instance`. -/
def compileProbeNoLastActual (I : GlobalRankEncoding.Instance) : ActualRankEncoding.Instance where
  queries := probeWidth I.queries + I.queries
  signs := probeWitnessSignsNoLast I.signs
  localCircuit := probeNoLastLocal I.signs
  outputCircuit := probeGatedOutput I.outputCircuit
  threshold := I.threshold

/-! ### `MinRankInstance` encoding and decision languages (G4) -/

/-- Graph-free instance `(q, F, g, K)` for optimal certified rank `μ(F, g)`. -/
structure MinRankInstance where
  queries : Nat
  localCircuit : (i : Fin queries) → BooleanCircuit i.val
  outputCircuit : BooleanCircuit queries
  threshold : Nat

def MinRankInstance.system (I : MinRankInstance) : System I.queries :=
  fun i p => (I.localCircuit i).eval p = true

/-- Predicate asserting that `I.outputCircuit` is the projection onto the final query bit. -/
def MinRankInstance.IsLastBit (I : MinRankInstance) : Prop :=
  ∃ h : 0 < I.queries, I.outputCircuit = BooleanCircuit.projection ⟨I.queries - 1, by omega⟩

/-- Decode a dependent list of `BooleanCircuit (base + i)` encodings. -/
def decodeLocalCircuits (base : Nat) : (k : Nat) → List (List Bool) →
    Option ((i : Fin k) → BooleanCircuit (base + i.val))
  | 0, [] => some fun i => i.elim0
  | k + 1, c :: cs => do
    let (hd, tail) ← readCircuit (base + 0) c
    if tail.isEmpty then
      let tl ← decodeLocalCircuits (base + 1) k cs
      pure fun i =>
        Fin.cases (motive := fun j : Fin (k + 1) => BooleanCircuit (base + j.val)) hd
          (fun j => cast (by congr 1; simp; omega) (tl j)) i
    else none
  | _, _ => none

/-- Self-delimiting encoding of `MinRankInstance`. -/
def encodeMinRank (I : MinRankInstance) : List Bool :=
  unary I.queries ++
    frame (frameWords (List.ofFn fun i => encodeCircuit (I.localCircuit i)))
      (frame (encodeCircuit I.outputCircuit) (encodeNat I.threshold))

/-- Inverse parser for `encodeMinRank`. -/
def readMinRank (bits : List Bool) : Option MinRankInstance := do
  let (q, r1) ← readUnary bits
  let (locFrame, r2) ← readFrame r1
  let (outBits, kBits) ← readFrame r2
  let locWords ← readFrameWords locFrame
  let locs ← decodeLocalCircuits 0 q locWords
  let (out, tail) ← readCircuit q outBits
  if tail.isEmpty then
    pure ⟨q, fun i => cast (by simp) (locs i), out, readNat kBits⟩
  else none

/-- Exact threshold characterization `μ(F, g) ≥ K`. -/
def MinRankAtLeast (I : MinRankInstance) (K : Nat) : Prop :=
  ∀ H : SignedDAG I.queries, RelativeValid H I.system →
    RankAtLeast H I.outputCircuit.eval (Completion H I.system) K

/-- `MIN-RANK-HIGH`: `μ(F, g) ≥ K` (with `K` in binary). -/
def MinRankHigh (bits : List Bool) : Prop :=
  ∃ I, readMinRank bits = some I ∧ MinRankAtLeast I I.threshold

/-- `MIN-RANK-HIGH` restricted to instances whose output is the last query bit. -/
def MinRankHighLastBit (bits : List Bool) : Prop :=
  ∃ I, readMinRank bits = some I ∧ I.IsLastBit ∧ MinRankAtLeast I I.threshold

/-- `MIN-RANK-LOW`: `μ(F, g) ≤ K` (equivalently `¬ μ(F, g) ≥ K + 1`). -/
def MinRankLow (bits : List Bool) : Prop :=
  ∃ I, readMinRank bits = some I ∧ ¬ MinRankAtLeast I (I.threshold + 1)

/-- Convert an `ActualRankEncoding.Instance` to a `MinRankInstance` by forgetting `signs`. -/
def ActualRankEncoding.toMinRank (I : ActualRankEncoding.Instance) : MinRankInstance where
  queries := I.queries
  localCircuit := I.localCircuit
  outputCircuit := I.outputCircuit
  threshold := I.threshold

def compileProbeMinRank (I : GlobalRankEncoding.Instance) : MinRankInstance :=
  ActualRankEncoding.toMinRank (compileProbeActual I)

def compileProbeNoLastMinRank (I : GlobalRankEncoding.Instance) : MinRankInstance :=
  ActualRankEncoding.toMinRank (compileProbeNoLastActual I)

/-! ### Prefix-formula consumer for splitting `encodeCircuit C ++ suffix` -/

/-- One step of consuming a single token from `unary pending ++ rem`.
When `pending = 0`, the state is unchanged; otherwise `pending` and `rem` shrink strictly. -/
def consumeFormulaStep (state : List Bool) : List Bool :=
  let pending := leadingOnes state
  let rem := state.drop (pending + 1)
  if pending = 0 then state
  else
    let b0 := rem[0]?.getD false
    let b1 := rem[1]?.getD false
    if !b0 && !b1 then
      -- literal (0, 0, b)
      unary (pending - 1) ++ rem.drop 3
    else if !b0 && b1 then
      let b2 := rem[2]?.getD false
      if !b2 then
        -- input (0, 1, 0, unary k)
        let k := leadingOnes (rem.drop 3)
        unary (pending - 1) ++ rem.drop (4 + k)
      else
        -- neg (0, 1, 1)
        unary pending ++ rem.drop 3
    else if b0 && !b1 then
      -- all / any (1, 0, d, unary k)
      let k := leadingOnes (rem.drop 3)
      unary (pending - 1 + k) ++ rem.drop (4 + k)
    else
      state

/-- Iterate `consumeFormulaStep` `code.length` times starting from `unary m ++ code`. -/
def skipFormulas (m : Nat) (code : List Bool) : List Bool :=
  (consumeFormulaStep^[code.length] (unary m ++ code)).drop 1

end NPOracle.GameComplexity
