import Theoretical.Witness.QuantumOracleCircuitModel
import Theoretical.Quantum.QuantumCompileModel
import Theoretical.Quantum.QuantumCompileUpperModel
import Theoretical.Witness.WitnessScheduleModel
import Theoretical.Witness.HiddenWitnessOptimumModel
import Theoretical.Machines.Core.ClockedLayerThresholdModel
import Theoretical.Witness.UniformQuantumCircuitModel
import Mathlib.Tactic.DeriveEncodable

open scoped BigOperators

namespace NPOracle.OracleDiagonal.QuantumReplace

open QuantumQuery QuantumQuery.GateCircuit QuantumQuery.GateCompile QuantumOracleCircuit
open UniformQuantumCircuit

section HelperFolding

/-- Fold a list of tagged entries (`.inl extra` absorbed into adjacent gate lists,
`.inr stage` kept as an active query stage) into `(prepare', stages')`. -/
def foldReplacedStages {H Addr : Type} {l : Library H} {w : Nat} :
    List (Call l w) → List (List (Call l w) ⊕ GateStage l Addr w) →
      List (Call l w) × List (GateStage l Addr w)
  | prep, [] => (prep, [])
  | prep, .inl extra :: rest => foldReplacedStages (prep ++ extra) rest
  | prep, .inr s :: rest =>
    let (tail, stages') := foldReplacedStages [] rest
    (prep, { s with gates := s.gates ++ tail } :: stages')

/-- Same fold on raw `BatchCode` entries for uniform `CircuitCode` translation. -/
def foldReplacedBatchCodes :
    List GateCode → List (List GateCode ⊕ BatchCode) → List GateCode × List BatchCode
  | prep, [] => (prep, [])
  | prep, .inl extra :: rest => foldReplacedBatchCodes (prep ++ extra) rest
  | prep, .inr (wd, ab, pl, kind, gs) :: rest =>
    let (tail, rest') := foldReplacedBatchCodes [] rest
    (prep, (wd, ab, pl, kind, gs ++ tail) :: rest')

/-- Pair each element of a list with its 0-based index, starting at `start`. -/
def zipIdx {α : Type} (start : Nat) : List α → List (Nat × α)
  | [] => []
  | x :: xs => (start, x) :: zipIdx (start + 1) xs

end HelperFolding

section M4Replacement

/-- Augmented gate alphabet adding fixed oracle-replacement gates indexed by `K`. -/
inductive ReplaceGate (G K : Type) where
  | base (g : G)
  | fixed (id : K)
  deriving DecidableEq

/-- Canonical equivalence `ReplaceGate G K ≃ G ⊕ K` preserving `Encodable` codes. -/
def ReplaceGate.equivSum (G K : Type) : ReplaceGate G K ≃ G ⊕ K where
  toFun | .base g => .inl g | .fixed k => .inr k
  invFun | .inl g => .base g | .inr k => .fixed k
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance {G K : Type} [Encodable G] [Encodable K] : Encodable (ReplaceGate G K) :=
  Encodable.ofEquiv (G ⊕ K) (ReplaceGate.equivSum G K)

/-- Linear isometry applying `batchPermutation f` on the register layout `l`. -/
noncomputable def batchOracleIsometry {wires : Nat} (l : Layout wires)
    (f : Bits l.addressBits → Bool) : State wires →ₗᵢ[ℂ] State wires :=
  permIsometry (l.basis.trans ((batchPermutation f).trans l.basis.symm))

/-- Lift a `Call lib wires` into `ReplaceGate G K`. -/
def liftBaseCall {G K : Type} {lib : Library G} {wires : Nat}
    {fixedLib : K → State wires →ₗᵢ[ℂ] State wires} (c : Call lib wires) :
    Call (⟨fun | .base g => lib.arity g | .fixed _ => wires,
           fun | .base g => lib.action g | .fixed k => fixedLib k⟩ : Library (ReplaceGate G K)) wires :=
  ⟨.base c.gate, c.order, c.fits⟩

/-- Library augmenting `lib` with fixed `wires`-qubit oracle-replacement gates. -/
noncomputable def replaceLib {G K : Type} (lib : Library G) (wires : Nat)
    (fixedAction : K → State wires →ₗᵢ[ℂ] State wires) : Library (ReplaceGate G K) where
  arity | .base g => lib.arity g | .fixed _ => wires
  action | .base g => lib.action g | .fixed k => fixedAction k

/-- Full-layer replacement oracle `O_*^z`: equals `O_bg` outside layer `q` and marks every
`(i, z i)` on layer `q`, independent of the unknown rank `k`. -/
noncomputable def fullLayerOracle (q : Nat) (bg : Oracle)
    (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))) : Oracle :=
  install q bg (witnessPayload q (fun _ => True) z)

/-- Number of direct stages in a `QuantumOracleCircuit.Program`. -/
def directStageCount {G V : Type} {lib : Library G} {wires : Nat}
    (p : Program lib V wires) : Nat :=
  (p.stages.filter fun s => s.direct).length

/-- Maximum address bit width among direct stages of a `QuantumOracleCircuit.Program`. -/
def maxDirectAddressBits {G V : Type} {lib : Library G} {wires : Nat}
    (p : Program lib V wires) : Nat :=
  ((p.stages.filter fun s => s.direct).map fun s => s.layout.addressBits).foldr max 0

/-- Paid stage width schedule (widths of non-direct stages with `0 < width`). -/
def paidSchedule {G V : Type} {lib : Library G} {wires : Nat}
    (p : Program lib V wires) : List Nat :=
  ((p.stages.filter fun s => !s.direct && decide (0 < s.layout.width)).map fun s => s.layout.width)

/-- Number of direct-flagged stages in a `GateQueryProgram`. -/
def gateDirectCount {G Addr : Type} {lib : Library G} {wires : Nat}
    (p : GateQueryProgram lib Addr wires) (direct : Nat → Bool) : Nat :=
  ((Finset.range p.stages.length).filter fun t => direct t = true).card

/-- Paid width schedule for a `GateQueryProgram` with a `direct : Nat → Bool` flag. -/
def gatePaidSchedule {G Addr : Type} {lib : Library G} {wires : Nat}
    (p : GateQueryProgram lib Addr wires) (direct : Nat → Bool) : List Nat :=
  ((zipIdx 0 p.stages).filter fun e => !direct e.1 && decide (0 < e.2.layout.width)).map
    fun e => e.2.layout.width

/-- Gate-level replacement library for a `QuantumOracleCircuit.Program` at fixed `(q, bg, z)`. -/
noncomputable def programReplaceLib {G V : Type} (lib : Library G) {wires : Nat}
    (p : Program lib V wires) (q : Nat) (bg : Oracle)
    (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q))) : Library (ReplaceGate G Nat) :=
  replaceLib lib wires fun t =>
    match p.stages[t]? with
    | none => LinearIsometry.id
    | some s => batchOracleIsometry s.layout (fun bits => fullLayerOracle q bg z (decodeAddress bits))

/-- Construct the M4 gate-level replacement program for `p : Program lib V wires` over
`programReplaceLib`: each direct stage becomes 1 fixed `O_*^z` gate, each zero-width verifier
stage is dropped (keeping its post-gates), and each positive-width verifier stage queries `OP_{2^q - 1}`
via `cutFn t` (supplied as the monotone-envelope threshold cut in `QuantumCompileReplace`). -/
noncomputable def replaceProgram {G V : Type} {lib : Library G} {wires : Nat}
    (p : Program lib V wires) (q : Nat) (bg : Oracle)
    (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q)))
    (cutFn : (t : Nat) → (s : Stage lib V wires) → Bits s.layout.addressBits → Fin ((2 ^ q - 1) + 2)) :
    GateQueryProgram (programReplaceLib lib p q bg z) (Fin ((2 ^ q - 1) + 2)) wires :=
  let lib' := programReplaceLib lib p q bg z
  let liftG (c : Call lib wires) : Call lib' wires := ⟨.base c.gate, c.order, c.fits⟩
  let entries : List (List (Call lib' wires) ⊕ GateStage lib' (Fin ((2 ^ q - 1) + 2)) wires) :=
    (zipIdx 0 p.stages).map fun (t, s) =>
      if s.direct then
        .inl (⟨.fixed t, Equiv.refl _, le_rfl⟩ :: s.gates.map liftG)
      else if 0 < s.layout.width then
        .inr ⟨s.layout, cutFn t s, s.gates.map liftG⟩
      else
        .inl (s.gates.map liftG)
  let (prep', stages') := foldReplacedStages (p.prepare.map liftG) entries
  ⟨p.input, prep', stages', p.output⟩

/-- Elementary-gate M4 replacement program: compiles every direct stage's `O_*^z` oracle into
reversible `{X, CNOT, CCNOT}` gates inside `sumLib lib elementaryLib`, adding
`maxDirectAddressBits p` shared clean ancilla wires. -/
noncomputable def replaceProgramElementary {G V : Type} {lib : Library G} {wires : Nat}
    (p : Program lib V wires) (q : Nat) (bg : Oracle)
    (z : Witnesses (2 ^ q - 1) (2 ^ (4 * q)))
    (cutFn : (t : Nat) → (s : Stage lib V wires) → Bits s.layout.addressBits → Fin ((2 ^ q - 1) + 2)) :
    GateQueryProgram (sumLib lib elementaryLib) (Fin ((2 ^ q - 1) + 2)) (wires + maxDirectAddressBits p) :=
  let ancCount := maxDirectAddressBits p
  let wires' := wires + ancCount
  have hw : wires ≤ wires' := Nat.le_add_right wires ancCount
  let lib' := sumLib lib elementaryLib
  let liftG (c : Call lib wires) : Call lib' wires' := liftLeftCall (embedCall hw c)
  let anc : List (Fin wires') :=
    List.ofFn fun i : Fin ancCount => ⟨wires + i.val, by have := i.isLt; omega⟩
  let entries : List (List (Call lib' wires') ⊕ GateStage lib' (Fin ((2 ^ q - 1) + 2)) wires') :=
    (zipIdx 0 p.stages).map fun (t, s) =>
      if s.direct then
        let og := (batchOracleGates hw s.layout anc
          (fun bits => fullLayerOracle q bg z (decodeAddress bits))).map liftRightCall
        .inl (og ++ s.gates.map liftG)
      else if 0 < s.layout.width then
        .inr ⟨embedLayout hw s.layout, cutFn t s, s.gates.map liftG⟩
      else
        .inl (s.gates.map liftG)
  let (prep', stages') := foldReplacedStages (p.prepare.map liftG) entries
  ⟨padBits p.input, prep', stages', p.output.map fun i => ⟨i.val, lt_of_lt_of_le i.isLt hw⟩⟩

/-- Gate-level replacement program for an abstract `GateQueryProgram lib (WitnessQuestion labels marks) wires`
over an arbitrary finite poset `S` (given replacement answers `directAns` for direct stages and
monotone-envelope cuts `cutFn` for paid stages). -/
noncomputable def replaceWitnessLib {G : Type} {labels marks wires : Nat} (lib : Library G)
    (p : GateQueryProgram lib (WitnessQuestion labels marks) wires)
    (directAns : Nat → Nat → Address labels marks → Bool)
    (z : Witnesses labels marks) : Library (ReplaceGate G Nat) :=
  let _ := directAns
  replaceLib lib wires fun t =>
    match p.stages[t]? with
    | none => LinearIsometry.id
    | some s =>
      batchOracleIsometry s.layout fun bits =>
        match s.decode bits with
        | .member addr => decide (z addr.1 = addr.2)
        | .nondet _ _ _ => false

noncomputable def replaceProgramWitness {G : Type} {labels marks a wires : Nat} {lib : Library G}
    (p : GateQueryProgram lib (WitnessQuestion labels marks) wires)
    (direct : Nat → Bool) (z : Witnesses labels marks)
    (cutFn : (t : Nat) → (s : GateStage lib (WitnessQuestion labels marks) wires) →
      Bits s.layout.addressBits → Fin (a + 2)) :
    GateQueryProgram (replaceWitnessLib lib p (fun _ _ _ => false) z) (Fin (a + 2)) wires :=
  let lib' := replaceWitnessLib lib p (fun _ _ _ => false) z
  let liftG (c : Call lib wires) : Call lib' wires := ⟨.base c.gate, c.order, c.fits⟩
  let entries := (zipIdx 0 p.stages).map fun (t, s) =>
    if direct t then
      .inl (⟨.fixed t, Equiv.refl _, le_rfl⟩ :: s.gates.map liftG)
    else if 0 < s.layout.width then
      .inr ⟨s.layout, cutFn t s, s.gates.map liftG⟩
    else
      .inl (s.gates.map liftG)
  let (prep', stages') := foldReplacedStages (p.prepare.map liftG) entries
  ⟨p.input, prep', stages', p.output⟩

/-- Uniform primitive-recursive syntax translator for M4 replacement on `CircuitCode`:
shifts base gate codes `g ↦ 2 * g`, replaces direct stage `t` with fixed gate `(2 * t + 1, [])`,
and folds zero-width stages into adjacent gate lists. -/
def replaceCircuitCode (raw : CircuitCode) : CircuitCode :=
  let (wires, input, prepare, stages, output) := raw
  let liftG (gc : GateCode) : GateCode := (2 * gc.1, gc.2)
  let entries := (zipIdx 0 stages).map fun (t, (wd, ab, pl, kind, gs)) =>
    match kind with
    | none => .inl ((2 * t + 1, []) :: gs.map liftG)
    | some v =>
      if 0 < wd then .inr (wd, ab, pl, some v, gs.map liftG)
      else .inl (gs.map liftG)
  let (prep', stages') := foldReplacedBatchCodes (prepare.map liftG) entries
  (wires, input, prep', stages', output)

end M4Replacement

section M6ThresholdLift

/-- Fixed single-code verifier library deciding the raw unary-tagged layer threshold predicate
`layerThreshold q cut O` using `ClockedLayerThreshold` (at most 1 base-oracle query per branch). -/
def thresholdVerifierLibrary : VerifierLibrary Unit (Nat × Nat × ClockedLayerThreshold.State) where
  step _ := fun (q, cut, st) =>
    match ClockedLayerThreshold.step q cut st with
    | .halt b => .halt b
    | .continueAt s => .continueAt (q, cut, s)
    | .choose y n => .choose (q, cut, y) (q, cut, n)
    | .ask w y n => .ask w (q, cut, y) (q, cut, n)
  initial _ word :=
    match ThresholdEncoding.readUnary word with
    | none => (0, 0, .reject)
    | some (q, bits) => (q, ThresholdEncoding.readNat bits,
        ClockedLayerThreshold.initial q (ThresholdEncoding.readNat bits))
  time _ n := 4 * n + 1
  space _ n := 6 * n + 1

/-- Length of the doubly unary-framed `decodeAddress`-compatible query register carrying
`unary (q + 1 + d) ++ unary q ++ bits_d`. -/
def frameAddressBits (q d : Nat) : Nat := 2 * q + 2 * d + 3

/-- Set the unary framing header `unary (q + 1 + d) ++ unary q` (all `true` positions) on `dst`. -/
def frameHeaderGates (q d : Nat) {w : Nat} (dst : Fin (frameAddressBits q d) → Fin w) :
    List (Call elementaryLib w) :=
  ((List.finRange (q + 1 + d)).map fun i => mkX (dst ⟨i.val, by unfold frameAddressBits; omega⟩)) ++
  ((List.finRange q).map fun i => mkX (dst ⟨q + 2 + d + i.val, by unfold frameAddressBits; omega⟩))

/-- Reversible `{X, CNOT}` circuit writing `unary (q + 1 + d) ++ unary q ++ src` into a clean
`frameAddressBits q d`-qubit register `dst` using `2 * q + 2 * d + 1` elementary gates. -/
def frameLaneGates (q d : Nat) {w : Nat} (src : Fin d → Fin w)
    (dst : Fin (frameAddressBits q d) → Fin w)
    (hdisj : ∀ i : Fin d, src i ≠ dst ⟨2 * q + d + 3 + i.val, by unfold frameAddressBits; omega⟩) :
    List (Call elementaryLib w) :=
  frameHeaderGates q d dst ++
    copyRegister src (fun i : Fin d => dst ⟨2 * q + d + 3 + i.val, by unfold frameAddressBits; omega⟩) hdisj

/-- Scratch wire index for lane `lane`, bit `b` in the framed-address ancilla block `[wires, ...)`. -/
def frameDst {wires n : Nat} (fa : Nat) (lane b : Nat) (h : wires + (lane * fa + b) < n) : Fin n :=
  ⟨wires + (lane * fa + b), h⟩

/-- Frame all `l.width` lanes of layout `l` from the first `wires` wires into fresh ancillas
starting at wire `wires`. -/
def frameBatchGates (q : Nat) {wires n : Nat} (hw : wires ≤ n) (l : Layout wires)
    (hanc : wires + l.width * frameAddressBits q l.addressBits ≤ n) : List (Call elementaryLib n) :=
  let fa := frameAddressBits q l.addressBits
  (List.finRange l.width).flatMap fun lane =>
    let src : Fin l.addressBits → Fin n := fun j =>
      let flat := finProdFinEquiv (lane, j)
      let orig := l.order ⟨flat.val, lt_of_lt_of_le flat.isLt (Nat.le_trans (Nat.le_add_right _ _) l.fits)⟩
      ⟨orig.val, lt_of_lt_of_le orig.isLt hw⟩
    let dst : Fin fa → Fin n := fun k =>
      let flat := finProdFinEquiv (lane, k)
      ⟨wires + flat.val, by have := flat.isLt; dsimp [fa] at this; omega⟩
    frameLaneGates q l.addressBits src dst (fun j h => by
      have hv := congrArg Fin.val h; dsimp [src, dst] at hv
      have hlt := (l.order ⟨(finProdFinEquiv (lane, j)).val,
        lt_of_lt_of_le (finProdFinEquiv (lane, j)).isLt (Nat.le_trans (Nat.le_add_right _ _) l.fits)⟩).isLt
      omega)

/-- Query layout on `n` wires pointing the `l.width` framed address registers at `[wires, ...)`
and keeping the `l.width` response (target) wires directly at their original positions from `l`. -/
def framedLayout (fa : Nat) {wires n : Nat} (hw : wires ≤ n) (l : Layout wires)
    (hanc : wires + l.width * fa ≤ n) : Layout n :=
  let fits : l.width * fa + l.width ≤ n := by have := l.fits; omega
  let slots : Fin (l.width * fa + l.width) → Fin n := fun i =>
    if hi : i.val < l.width * fa then
      ⟨wires + i.val, by omega⟩
    else
      let lane := i.val - l.width * fa
      let orig := l.order ⟨l.width * l.addressBits + lane, by have := l.fits; omega⟩
      ⟨orig.val, lt_of_lt_of_le orig.isLt hw⟩
  ⟨l.width, fa, fits, placePerm slots⟩

/-- Lift a binary-decoded `GateQueryProgram` for `OP_{2^q - 1}` into a `QuantumOracleCircuit.Program`
querying `thresholdVerifierLibrary` (with `0` direct stages, identical `paidRounds`,
`p.maxWidth * (2q + 2*maxAddr + 3)` ancillas, and `2 * ∑ width * (2q + 2d + 1)` extra gates). -/
noncomputable def liftOrderedBinaryProgram (q : Nat) {G : Type} {lib : Library G} {wires : Nat}
    (p : GateQueryProgram lib (Fin ((2 ^ q - 1) + 2)) wires)
    (hmaxW : ∀ s ∈ p.stages, s.layout.width ≤ p.maxWidth)
    (hmaxA : ∀ s ∈ p.stages, s.layout.addressBits ≤ p.maxAddressBits) :
    Program (sumLib lib elementaryLib) Unit (wires + p.maxWidth * frameAddressBits q p.maxAddressBits) :=
  let lib' := sumLib lib elementaryLib
  let wires' := wires + p.maxWidth * frameAddressBits q p.maxAddressBits
  have hw : wires ≤ wires' := Nat.le_add_right _ _
  let liftG (c : Call lib wires) : Call lib' wires' := liftLeftCall (embedCall hw c)
  let rec go : (ss : List (GateStage lib (Fin ((2 ^ q - 1) + 2)) wires)) →
      (∀ s ∈ ss, s ∈ p.stages) → List (Call lib' wires') × List (Stage lib' Unit wires')
    | [], _ => ([], [])
    | s :: rest, hmem =>
      have hs := hmem s List.mem_cons_self
      have hanc : wires + s.layout.width * frameAddressBits q s.layout.addressBits ≤ wires' := by
        have hw1 := hmaxW s hs
        have ha1 := hmaxA s hs
        have hfa : frameAddressBits q s.layout.addressBits ≤ frameAddressBits q p.maxAddressBits := by
          unfold frameAddressBits; omega
        have := Nat.mul_le_mul hw1 hfa
        dsimp [wires']; omega
      let fg := frameBatchGates q hw s.layout hanc
      let pre := fg.map liftRightCall
      let post := fg.reverse.map liftRightCall
      let lay := framedLayout (frameAddressBits q s.layout.addressBits) hw s.layout hanc
      let (nextPre, rest') := go rest (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
      (pre, ⟨lay, .verifier (), post ++ s.gates.map liftG ++ nextPre⟩ :: rest')
  let (firstPre, stages') := go p.stages (fun _ h => h)
  ⟨padBits p.input, p.prepare.map liftG ++ firstPre, stages',
    p.output.map fun i => ⟨i.val, lt_of_lt_of_le i.isLt hw⟩⟩

/-- Frame + decode all `l.width` lanes for an arbitrary decoder `dec : Bits l.addressBits → Fin (a + 2)`
into `frameAddressBits q (q + 1)` using `lookupGates` and shared clean ancillas `anc`. -/
def frameGeneralBatchGates (q : Nat) {wires n : Nat} (hw : wires ≤ n) (l : Layout wires)
    (dec : Bits l.addressBits → Fin ((2 ^ q - 1) + 2))
    (hanc : wires + l.width * frameAddressBits q (q + 1) ≤ n)
    (anc : List (Fin n)) : List (Call elementaryLib n) :=
  let fa := frameAddressBits q (q + 1)
  (List.finRange l.width).flatMap fun lane =>
    let src : Fin l.addressBits → Fin n := fun j =>
      let flat := finProdFinEquiv (lane, j)
      let orig := l.order ⟨flat.val, lt_of_lt_of_le flat.isLt (Nat.le_trans (Nat.le_add_right _ _) l.fits)⟩
      ⟨orig.val, lt_of_lt_of_le orig.isLt hw⟩
    let dst : Fin fa → Fin n := fun k =>
      let flat := finProdFinEquiv (lane, k)
      ⟨wires + flat.val, by have := flat.isLt; dsimp [fa] at this; omega⟩
    let payload : Fin (q + 1) → Fin n := fun j =>
      dst ⟨2 * q + (q + 1) + 3 + j.val, by dsimp [fa, frameAddressBits]; omega⟩
    frameHeaderGates q (q + 1) dst ++
      lookupGates src payload anc (fun bits => binaryTranscript (q + 1) (dec bits).val)

/-- Lift ANY `GateQueryProgram` for `OP_{2^q - 1}` (with arbitrary `decode`) into a
`QuantumOracleCircuit.Program` querying `thresholdVerifierLibrary`. -/
noncomputable def liftOrderedGeneralProgram (q : Nat) {G : Type} {lib : Library G} {wires : Nat}
    (p : GateQueryProgram lib (Fin ((2 ^ q - 1) + 2)) wires)
    (hmaxW : ∀ s ∈ p.stages, s.layout.width ≤ p.maxWidth) :
    Program (sumLib lib elementaryLib) Unit
      (wires + p.maxWidth * frameAddressBits q (q + 1) + p.maxAddressBits) :=
  let lib' := sumLib lib elementaryLib
  let fa := frameAddressBits q (q + 1)
  let base := wires + p.maxWidth * fa
  let wires' := base + p.maxAddressBits
  have hw : wires ≤ wires' := by omega
  let liftG (c : Call lib wires) : Call lib' wires' := liftLeftCall (embedCall hw c)
  let anc : List (Fin wires') :=
    List.ofFn fun i : Fin p.maxAddressBits => ⟨base + i.val, by have := i.isLt; omega⟩
  let rec go : (ss : List (GateStage lib (Fin ((2 ^ q - 1) + 2)) wires)) →
      (∀ s ∈ ss, s ∈ p.stages) → List (Call lib' wires') × List (Stage lib' Unit wires')
    | [], _ => ([], [])
    | s :: rest, hmem =>
      have hs := hmem s List.mem_cons_self
      have hanc : wires + s.layout.width * fa ≤ wires' := by
        have := Nat.mul_le_mul_right fa (hmaxW s hs); dsimp [wires', base]; omega
      let fg := frameGeneralBatchGates q hw s.layout s.decode hanc anc
      let lay := framedLayout fa hw s.layout hanc
      let (nextPre, rest') := go rest (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
      (fg.map liftRightCall, ⟨lay, .verifier (), fg.reverse.map liftRightCall ++ s.gates.map liftG ++ nextPre⟩ :: rest')
  let (firstPre, stages') := go p.stages (fun _ h => h)
  ⟨padBits p.input, p.prepare.map liftG ++ firstPre, stages',
    p.output.map fun i => ⟨i.val, lt_of_lt_of_le i.isLt hw⟩⟩

/-- Evaluate a `WireCode` swap list on a natural-number wire index. -/
def evalWireCode (swaps : WireCode) (x : Nat) : Nat :=
  swaps.foldl (fun cur (a, b) => if cur = a then b else if cur = b then a else cur) x

/-- Uniform computable `CircuitCode` translator lifting a binary-decoded `OP_{2^q - 1}` circuit
(given as a `CircuitCode` whose verifier batches represent `OP_{2^q - 1}` queries) to the
framed `sumLib lib elementaryLib` circuit querying `thresholdVerifierLibrary`. -/
def liftThresholdCircuitCode (q : Nat) (raw : CircuitCode) : CircuitCode :=
  let (wires, input, prepare, stages, output) := raw
  let maxW := (stages.map fun b => b.1).foldr max 0
  let maxA := (stages.map fun b => b.2.1).foldr max 0
  let wires' := wires + maxW * frameAddressBits q maxA
  let liftL (gc : GateCode) : GateCode := (2 * gc.1, gc.2)
  let mkXCode (t : Nat) : GateCode := (2 * 0 + 1, [(0, t)])
  let mkCNOTCode (c t : Nat) : GateCode := (2 * 3 + 1, placeListSwapsAux wires' 0 [c, t])
  let frameCodes (wd ab : Nat) (pl : WireCode) : List GateCode :=
    let fa := frameAddressBits q ab
    (List.range wd).flatMap fun lane =>
      let base := wires + lane * fa
      ((List.range (q + 1 + ab)).map fun i => mkXCode (base + i)) ++
      ((List.range q).map fun i => mkXCode (base + q + 2 + ab + i)) ++
      ((List.range ab).map fun j =>
        mkCNOTCode (evalWireCode pl (lane * ab + j)) (base + 2 * q + ab + 3 + j))
  let rec go : List BatchCode → List GateCode × List BatchCode
    | [] => ([], [])
    | (wd, ab, pl, _, gs) :: rest =>
      let fa := frameAddressBits q ab
      let fg := frameCodes wd ab pl
      let slots := (List.range (wd * fa)).map (wires + ·) ++
        (List.range wd).map fun lane => evalWireCode pl (wd * ab + lane)
      let pl' := placeListSwapsAux wires' 0 slots
      let (nextPre, rest') := go rest
      (fg, (wd, fa, pl', some 0, fg.reverse ++ gs.map liftL ++ nextPre) :: rest')
  let (firstPre, stages') := go stages
  (wires', input ++ List.replicate (wires' - wires) false,
    prepare.map liftL ++ firstPre, stages', output)

end M6ThresholdLift

end NPOracle.OracleDiagonal.QuantumReplace
