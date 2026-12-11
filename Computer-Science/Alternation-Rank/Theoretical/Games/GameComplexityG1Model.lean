import Theoretical.Rank.GlobalRankEncodingModel
import Theoretical.Games.GameDAGModel
import Theoretical.Machines.SAT.RawSATBatchModel
import Theoretical.Machines.BitOracle.BitWriterModel
import Mathlib.Basic.Real.Basic

/-! Definitions for G1: succinct circuit encoding of 2-prover 1-round games,
explicit-index `GlobalRankEncoding` compilation, and token-stream formula
rewiring helpers shared with G3 and G5 (§16, G.2). -/

namespace NPOracle.GameComplexity

open ThresholdEncoding ActualRankEncoding RawSATBatch SATQueryCertificate CertificateVerifier

/-- A succinct 2-prover 1-round game specified by Boolean circuits for the two
question generators and the verifier acceptance predicate. -/
structure SuccinctGame where
  r : Nat
  q₁ : Nat
  q₂ : Nat
  a₁ : Nat
  a₂ : Nat
  question₁ : Fin q₁ → BooleanCircuit r
  question₂ : Fin q₂ → BooleanCircuit r
  accept : BooleanCircuit (r + a₁ + a₂)

/-- Pack a random tape and two prover answers into a single transcript. -/
def packAcceptInput {r a₁ a₂ : Nat} (tape : Transcript r)
    (rep₁ : Transcript a₁) (rep₂ : Transcript a₂) : Transcript (r + a₁ + a₂) :=
  Fin.append (Fin.append tape rep₁) rep₂

namespace SuccinctGame

/-- The finite 2-prover 1-round game induced by a `SuccinctGame`. -/
def toGame (G : SuccinctGame) : GameDAG.Game G.r G.q₁ G.q₂ G.a₁ G.a₂ where
  question₁ tape j := (G.question₁ j).eval (binaryTranscript G.r tape.val)
  question₂ tape j := (G.question₂ j).eval (binaryTranscript G.r tape.val)
  accept tape rep₁ rep₂ :=
    G.accept.eval (packAcceptInput (binaryTranscript G.r tape.val) rep₁ rep₂)

/-- Exact optimal count of accepting random coins `M = 2^R ω`. -/
def OptimalCount (G : SuccinctGame) (M : Nat) : Prop :=
  G.toGame.OptimalCount M

/-- Canonical natural-number optimal accepting coin count `M`. -/
noncomputable def optimalCount (G : SuccinctGame) : Nat :=
  letI := Classical.propDecidable
  ((List.range (2 ^ G.r + 1)).filter fun m => decide (G.toGame.OptimalCount m)).headD 0

/-- Classical value `ω = M / 2^R ∈ [0, 1]`. -/
noncomputable def value (G : SuccinctGame) : ℝ :=
  (G.optimalCount : ℝ) / (2 ^ G.r : ℝ)

/-- Gate-plus-formula-node size of a single `BooleanCircuit`. -/
def circuitSize {n : Nat} (C : BooleanCircuit n) : Nat :=
  C.gateCount + C.formulaNodes + 1

/-- Total combinatorial size of a succinct game. -/
def size (G : SuccinctGame) : Nat :=
  G.r + G.q₁ + G.q₂ + G.a₁ + G.a₂ +
    total (fun j => circuitSize (G.question₁ j)) +
    total (fun j => circuitSize (G.question₂ j)) +
    circuitSize G.accept + 1

end SuccinctGame

/-- Prefix-framed decoder complementing `SATQueryCertificate.frame`. -/
def readFrame (bits : List Bool) : Option (List Bool × List Bool) := do
  let (len, rest) ← readUnary bits
  if len ≤ rest.length then some (rest.take len, rest.drop len) else none

/-- Decode a fixed-length list of `BooleanCircuit n` encodings with no trailing bits. -/
def decodeCircuitArray (n : Nat) : (k : Nat) → List (List Bool) → Option (Fin k → BooleanCircuit n)
  | 0, [] => some Fin.elim0
  | k + 1, c :: cs => do
    let (hd, tail) ← readCircuit n c
    if tail.isEmpty then
      let tl ← decodeCircuitArray n k cs
      pure (Fin.cons hd tl)
    else none
  | _, _ => none

/-- Self-delimiting bit-string encoding of a `SuccinctGame`. -/
def encodeGame (G : SuccinctGame) : List Bool :=
  unary G.r ++ unary G.q₁ ++ unary G.q₂ ++ unary G.a₁ ++ unary G.a₂ ++
    frame (frameWords (List.ofFn fun j => encodeCircuit (G.question₁ j)))
      (frame (frameWords (List.ofFn fun j => encodeCircuit (G.question₂ j)))
        (encodeCircuit G.accept))

/-- Inverse parser for `encodeGame`. -/
def readGame (bits : List Bool) : Option SuccinctGame := do
  let (r, r1) ← readUnary bits
  let (q₁, r2) ← readUnary r1
  let (q₂, r3) ← readUnary r2
  let (a₁, r4) ← readUnary r3
  let (a₂, r5) ← readUnary r4
  let (q1Frame, r6) ← readFrame r5
  let (q2Frame, accBits) ← readFrame r6
  let q1Words ← readFrameWords q1Frame
  let q2Words ← readFrameWords q2Frame
  let question₁ ← decodeCircuitArray r q₁ q1Words
  let question₂ ← decodeCircuitArray r q₂ q2Words
  let (accept, tail) ← readCircuit (r + a₁ + a₂) accBits
  if tail.isEmpty then pure ⟨r, q₁, q₂, a₁, a₂, question₁, question₂, accept⟩ else none

/-! ### Token-stream wire remapping for encoded formulas -/

inductive TokState where
  | tag0 | tag0_ | tag01_ | litVal | tag1_ | tag10_ | skipUnary | inUnaryStart | inUnaryCont
  deriving DecidableEq

instance : Fintype TokState :=
  Fintype.ofList [.tag0, .tag0_, .tag01_, .litVal, .tag1_, .tag10_, .skipUnary, .inUnaryStart, .inUnaryCont]
    (by intro s; cases s <;> simp)

def tokStep : TokState → Bool → TokState
  | .tag0, false => .tag0_
  | .tag0, true => .tag1_
  | .tag0_, false => .litVal
  | .tag0_, true => .tag01_
  | .tag01_, false => .inUnaryStart
  | .tag01_, true => .tag0
  | .litVal, _ => .tag0
  | .tag1_, false => .tag10_
  | .tag1_, true => .tag0
  | .tag10_, _ => .skipUnary
  | .skipUnary, true => .skipUnary
  | .skipUnary, false => .tag0
  | .inUnaryStart, true => .inUnaryCont
  | .inUnaryStart, false => .tag0
  | .inUnaryCont, true => .inUnaryCont
  | .inUnaryCont, false => .tag0

/-- Marks bits outside the unary wire-index payload of `.input` tokens. -/
def tokenIsRaw : BitStream.Table :=
  ⟨TokState, inferInstance, .tag0, fun s b =>
    (tokStep s b, some (decide (s ≠ .inUnaryStart ∧ s ≠ .inUnaryCont))), fun _ => none⟩

/-- Marks the very first bit of each `.input` token's unary wire-index payload. -/
def tokenIsInputStart : BitStream.Table :=
  ⟨TokState, inferInstance, .tag0, fun s b =>
    (tokStep s b, some (decide (s == .inUnaryStart))), fun _ => none⟩

/-- Count leading `true` bits (matches `indexOnes` in `BitWriterModel`). -/
def leadingOnes (w : List Bool) : Nat :=
  (BitEmit.indexOnes.apply false w).length

/-- Rewrite every `.input k` payload inside concatenated `encodeFormula` bits to `unary (f k)`. -/
def remapFormulaBits (f : Nat → Nat) (code : List Bool) : List Bool :=
  let raw := tokenIsRaw.apply false code
  let start := tokenIsInputStart.apply false code
  (List.range code.length).flatMap fun t =>
    if start[t]?.getD false then unary (f (leadingOnes (code.drop t)))
    else if raw[t]?.getD false then [code[t]?.getD false]
    else []

/-! ### Compositional circuit gate banks -/

/-- A `BooleanCircuit m` without a designated output wire. -/
structure GateBank (m : Nat) where
  gateCount : Nat
  gate : (i : Fin gateCount) → UnboundedFormula (Fin (m + i.val))

/-- Wire-index map embedding an `n`-input subcircuit at gate offset `base` inside an `m`-input bank. -/
def remapWireNat (m n base : Nat) (wire : Nat → Nat) (j : Nat) : Nat :=
  if j < n then wire j else m + (base + (j - n))

def remapWireFin {m n base k : Nat} (wire : Fin n → Fin m) (j : Fin (n + k)) :
    Fin (m + (base + k)) :=
  if h : j.val < n then ⟨(wire ⟨j.val, h⟩).val, by omega⟩
  else ⟨m + (base + (j.val - n)), by omega⟩

namespace GateBank

def empty (m : Nat) : GateBank m where
  gateCount := 0
  gate i := i.elim0

def append {m n : Nat} (B : GateBank m) (wire : Fin n → Fin m) (D : BooleanCircuit n) :
    GateBank m where
  gateCount := B.gateCount + D.gateCount
  gate i :=
    if h : i.val < B.gateCount then B.gate ⟨i.val, h⟩
    else
      let d : Fin D.gateCount := ⟨i.val - B.gateCount, by omega⟩
      (D.gate d).renameInputs fun j =>
        ⟨(remapWireFin (base := B.gateCount) wire j).val, by
          have := (remapWireFin (base := B.gateCount) wire j).isLt; dsimp [d] at this; omega⟩

def appendArray {m n : Nat} (wire : Fin n → Fin m) :
    {t : Nat} → GateBank m → (Fin t → BooleanCircuit n) → GateBank m
  | 0, B, _ => B
  | _ + 1, B, Ds => (appendArray wire B (Fin.init Ds)).append wire (Ds (Fin.last _))

def pushOutput {m : Nat} (B : GateBank m) (f : UnboundedFormula (Fin (m + B.gateCount))) :
    BooleanCircuit m where
  gateCount := B.gateCount + 1
  gate i :=
    if h : i.val < B.gateCount then B.gate ⟨i.val, h⟩
    else cast (by congr 2; omega) f
  output := Fin.last (m + B.gateCount)

def encode {m : Nat} (B : GateBank m) : List Bool :=
  encodeFields fun i => encodeFormula (B.gate i)

def nodes {m : Nat} (B : GateBank m) : Nat :=
  total fun i => (B.gate i).size

def prefixGates {n t : Nat} (Ds : Fin t → BooleanCircuit n) (k : Nat) : Nat :=
  ((List.finRange t).take k |>.map fun j => (Ds j).gateCount).sum

end GateBank

/-! ### Explicit-index G1 game compiler -/

abbrev clockWidth (r : Nat) : Nat := r + 1
abbrev featureWidth (q₁ q₂ : Nat) : Nat := 1 + q₁ + q₂
abbrev replyWidth (a₁ a₂ : Nat) : Nat := 2 * a₁ + 2 * a₂
abbrev gameQueries (r q₁ q₂ a₁ a₂ : Nat) : Nat :=
  clockWidth r + (featureWidth q₁ q₂ + replyWidth a₁ a₂)

def explicitGuard (q₁ q₂ a₁ a₂ : Nat)
    (i : Fin (replyWidth a₁ a₂)) (j : Fin (featureWidth q₁ q₂)) : Bool :=
  (j.val == 0) ||
    if i.val < 2 * a₁ then decide (1 ≤ j.val ∧ j.val < 1 + q₁)
    else decide (1 + q₁ ≤ j.val)

def compilePos (r q₁ q₂ a₁ _a₂ i j : Nat) : Bool :=
  let c := clockWidth r
  let f := featureWidth q₁ q₂
  if c + f ≤ i then
    if c ≤ j ∧ j < c + f then
      ((j - c) == 0) ||
        if i - (c + f) < 2 * a₁ then decide (1 ≤ j - c ∧ j - c < 1 + q₁)
        else decide (1 + q₁ ≤ j - c)
    else false
  else false

def compileNeg (r q₁ q₂ a₁ a₂ i j : Nat) : Bool :=
  let c := clockWidth r
  let f := featureWidth q₁ q₂
  (decide (j < c) && decide (i < c + f)) || compilePos r q₁ q₂ a₁ a₂ i j

/-- Explicit computable signed DAG for the 3-stage G1 layout. -/
def compileSigns (r q₁ q₂ a₁ a₂ : Nat) : Signs (gameQueries r q₁ q₂ a₁ a₂) where
  positive i j := compilePos r q₁ q₂ a₁ a₂ i.val j.val
  negative i j := compileNeg r q₁ q₂ a₁ a₂ i.val j.val

def tapeWireNat (j : Nat) : Nat := j

def acceptWireNat (r q₁ q₂ a₁ j : Nat) : Nat :=
  if j < r then j
  else if j < r + a₁ then r + 2 + q₁ + q₂ + 2 * (j - r)
  else r + 2 + q₁ + q₂ + 2 * a₁ + 2 * (j - (r + a₁))

def tapeWire (r q₁ q₂ a₁ a₂ : Nat) (j : Fin r) : Fin (gameQueries r q₁ q₂ a₁ a₂) :=
  ⟨tapeWireNat j.val, by have := j.isLt; simp only [tapeWireNat, gameQueries, clockWidth, featureWidth, replyWidth]; omega⟩

def acceptWire (r q₁ q₂ a₁ a₂ : Nat) (j : Fin (r + a₁ + a₂)) : Fin (gameQueries r q₁ q₂ a₁ a₂) :=
  ⟨acceptWireNat r q₁ q₂ a₁ j.val, by
    have := j.isLt; simp only [acceptWireNat, gameQueries, clockWidth, featureWidth, replyWidth]
    split <;> [omega; (split <;> omega)]⟩

/-- Gate bank embedding `G.question₁`, `G.question₂`, and `G.accept` in sequence. -/
def compileGameBank (G : SuccinctGame) : GateBank (gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂) :=
  let tw := tapeWire G.r G.q₁ G.q₂ G.a₁ G.a₂
  let aw := acceptWire G.r G.q₁ G.q₂ G.a₁ G.a₂
  let b1 := GateBank.appendArray tw (GateBank.empty _) G.question₁
  let b2 := GateBank.appendArray tw b1 G.question₂
  b2.append aw G.accept

def q1Base (G : SuccinctGame) (j : Nat) : Nat := GateBank.prefixGates G.question₁ j
def q1Total (G : SuccinctGame) : Nat := GateBank.prefixGates G.question₁ G.q₁
def q2Base (G : SuccinctGame) (j : Nat) : Nat := q1Total G + GateBank.prefixGates G.question₂ j
def q2Total (G : SuccinctGame) : Nat := GateBank.prefixGates G.question₂ G.q₂
def accBase (G : SuccinctGame) : Nat := q1Total G + q2Total G
def totalSubGates (G : SuccinctGame) : Nat := accBase G + G.accept.gateCount

def q1OutNat (G : SuccinctGame) (j : Fin G.q₁) : Nat :=
  remapWireNat (gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂) G.r (q1Base G j.val) tapeWireNat
    (G.question₁ j).output.val

def q2OutNat (G : SuccinctGame) (j : Fin G.q₂) : Nat :=
  remapWireNat (gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂) G.r (q2Base G j.val) tapeWireNat
    (G.question₂ j).output.val

def accOutNat (G : SuccinctGame) : Nat :=
  remapWireNat (gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂) (G.r + G.a₁ + G.a₂) (accBase G)
    (acceptWireNat G.r G.q₁ G.q₂ G.a₁) G.accept.output.val

/-- Final conjunction gate checking phase, flag, question keys, dual-rail complements, and acceptance. -/
def finalGameFormula (r q₁ q₂ a₁ a₂ tot : Nat)
    (o1 : Fin q₁ → Fin (gameQueries r q₁ q₂ a₁ a₂ + tot))
    (o2 : Fin q₂ → Fin (gameQueries r q₁ q₂ a₁ a₂ + tot))
    (oAcc : Fin (gameQueries r q₁ q₂ a₁ a₂ + tot)) :
    UnboundedFormula (Fin (gameQueries r q₁ q₂ a₁ a₂ + tot)) :=
  have hq : gameQueries r q₁ q₂ a₁ a₂ = r + 1 + (1 + q₁ + q₂ + (2 * a₁ + 2 * a₂)) := rfl
  let cPhase : UnboundedFormula _ := .neg (.input ⟨r, by omega⟩)
  let cFlag : UnboundedFormula _ := .input ⟨r + 1, by omega⟩
  let cQ1 : UnboundedFormula _ := .all fun j : Fin q₁ =>
    UnboundedFormula.agree (.input ⟨r + 2 + j.val, by omega⟩) (.input (o1 j))
  let cQ2 : UnboundedFormula _ := .all fun j : Fin q₂ =>
    UnboundedFormula.agree (.input ⟨r + 2 + q₁ + j.val, by omega⟩) (.input (o2 j))
  let cA1 : UnboundedFormula _ := .all fun j : Fin a₁ =>
    UnboundedFormula.xor
      (.input ⟨r + 2 + q₁ + q₂ + 2 * j.val, by omega⟩)
      (.input ⟨r + 2 + q₁ + q₂ + 2 * j.val + 1, by omega⟩)
  let cA2 : UnboundedFormula _ := .all fun j : Fin a₂ =>
    UnboundedFormula.xor
      (.input ⟨r + 2 + q₁ + q₂ + 2 * a₁ + 2 * j.val, by omega⟩)
      (.input ⟨r + 2 + q₁ + q₂ + 2 * a₁ + 2 * j.val + 1, by omega⟩)
  let cAcc : UnboundedFormula _ := .input oAcc
  cPhase.both (cFlag.both (cQ1.both (cQ2.both (cA1.both (cA2.both cAcc)))))

private theorem prefixGates_add_le {n t : Nat} (Ds : Fin t → BooleanCircuit n) (j : Fin t) :
    GateBank.prefixGates Ds j.val + (Ds j).gateCount ≤ GateBank.prefixGates Ds t := by
  unfold GateBank.prefixGates
  have hlen : (List.finRange t).take t = List.finRange t := List.take_of_length_le (by simp)
  rw [hlen]
  have htake : (List.finRange t).take (j.val + 1) = (List.finRange t).take j.val ++ [j] := by
    rw [List.take_succ_eq_append_getElem (by simp)]
    simp
  have hsplit := (List.take_append_drop (j.val + 1) (List.finRange t)).symm
  rw [htake] at hsplit
  conv_rhs => rw [hsplit]
  simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  omega

private theorem appendArray_gateCount {m n t : Nat} (wire : Fin n → Fin m)
    (B : GateBank m) (Ds : Fin t → BooleanCircuit n) :
    (GateBank.appendArray wire B Ds).gateCount = B.gateCount + GateBank.prefixGates Ds t := by
  induction t generalizing B with
  | zero => simp [GateBank.appendArray, GateBank.prefixGates]
  | succ t ih =>
    simp only [GateBank.appendArray, GateBank.append, ih]
    unfold GateBank.prefixGates
    rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp),
      List.finRange_succ_last, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, List.map_map]
    change B.gateCount + (List.map (fun j : Fin t => (Ds j.castSucc).gateCount) (List.finRange t)).sum +
        (Ds (Fin.last t)).gateCount =
      B.gateCount + ((List.map (fun j : Fin t => (Ds j.castSucc).gateCount) (List.finRange t)).sum +
        (Ds (Fin.last t)).gateCount)
    omega

theorem compileGameBank_gateCount (G : SuccinctGame) :
    (compileGameBank G).gateCount = totalSubGates G := by
  simp only [compileGameBank, GateBank.append, appendArray_gateCount, GateBank.empty,
    totalSubGates, accBase, q1Total, q2Total, Nat.zero_add]

theorem q1OutNat_lt (G : SuccinctGame) (j : Fin G.q₁) :
    q1OutNat G j < gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂ + (compileGameBank G).gateCount := by
  rw [compileGameBank_gateCount]
  have hq : gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂ = G.r + 1 + (1 + G.q₁ + G.q₂ + (2 * G.a₁ + 2 * G.a₂)) := rfl
  unfold q1OutNat remapWireNat tapeWireNat
  have ho := (G.question₁ j).output.isLt
  have hp := prefixGates_add_le G.question₁ j
  change _ ≤ q1Total G at hp
  unfold totalSubGates accBase q1Base
  split <;> omega

theorem q2OutNat_lt (G : SuccinctGame) (j : Fin G.q₂) :
    q2OutNat G j < gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂ + (compileGameBank G).gateCount := by
  rw [compileGameBank_gateCount]
  have hq : gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂ = G.r + 1 + (1 + G.q₁ + G.q₂ + (2 * G.a₁ + 2 * G.a₂)) := rfl
  unfold q2OutNat remapWireNat tapeWireNat
  have ho := (G.question₂ j).output.isLt
  have hp := prefixGates_add_le G.question₂ j
  change _ ≤ q2Total G at hp
  unfold totalSubGates accBase q2Base
  split <;> omega

theorem accOutNat_lt (G : SuccinctGame) :
    accOutNat G < gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂ + (compileGameBank G).gateCount := by
  rw [compileGameBank_gateCount]
  have hq : gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂ = G.r + 1 + (1 + G.q₁ + G.q₂ + (2 * G.a₁ + 2 * G.a₂)) := rfl
  unfold accOutNat remapWireNat acceptWireNat
  have ho := G.accept.output.isLt
  unfold totalSubGates
  split <;> [split <;> [omega; (split <;> omega)]; omega]

/-- Explicit computable output circuit `g` for the compiled G1 game. -/
def compileOutput (G : SuccinctGame) : BooleanCircuit (gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂) :=
  (compileGameBank G).pushOutput <|
    finalGameFormula G.r G.q₁ G.q₂ G.a₁ G.a₂ (compileGameBank G).gateCount
      (fun j => ⟨q1OutNat G j, q1OutNat_lt G j⟩)
      (fun j => ⟨q2OutNat G j, q2OutNat_lt G j⟩)
      ⟨accOutNat G, accOutNat_lt G⟩

/-- Compile a succinct game `G` and binary threshold `K` into a `GlobalRankEncoding.Instance`. -/
def compileGame (G : SuccinctGame) (K : Nat) : GlobalRankEncoding.Instance where
  queries := gameQueries G.r G.q₁ G.q₂ G.a₁ G.a₂
  signs := compileSigns G.r G.q₁ G.q₂ G.a₁ G.a₂
  outputCircuit := compileOutput G
  threshold := K

end NPOracle.GameComplexity
