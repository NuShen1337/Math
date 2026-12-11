import Theoretical.Quantum.QuantumCompileGatesModel
import Theoretical.Quantum.OrderedGramSDPModel
import Theoretical.Quantum.PosetQueryEquivalenceModel
import Theoretical.Quantum.OrderedSpectrumOptimumModel
import Theoretical.Quantum.QuantumIntervalsModel

open scoped BigOperators

namespace NPOracle.QuantumQuery.GateCompile

open GateCircuit
open OracleDiagonal.QuantumOracleCircuit (Layout)

/-- One coherent parallel oracle query stage inside a gate-level query program:
it selects `layout.width` disjoint `(addressBits, 1)` lane pairs on `wires` qubits,
decodes each `addressBits`-bit address register to `Addr`, applies the XOR oracle,
and then executes `gates`. -/
structure GateStage {G : Type} (lib : Library G) (Addr : Type) (wires : Nat) where
  layout : Layout wires
  decode : Bits layout.addressBits → Addr
  gates : List (Call lib wires)

/-- Spectator (non-query) wires available during a single query stage. -/
def GateStage.workspaceWires {G Addr : Type} {lib : Library G} {wires : Nat}
    (s : GateStage lib Addr wires) : Nat :=
  wires - (s.layout.width * s.layout.addressBits + s.layout.width)

/-- A concrete general gate-level quantum oracle query program over an arbitrary
finite-arity gate library `lib : Library G`. -/
structure GateQueryProgram {G : Type} (lib : Library G) (Addr : Type) (wires : Nat) where
  input : Bits wires := fun _ => false
  prepare : List (Call lib wires)
  stages : List (GateStage lib Addr wires)
  output : Option (Fin wires)

section Resources

variable {G Addr : Type} {lib : Library G} {wires : Nat}

def GateQueryProgram.totalWires (_ : GateQueryProgram lib Addr wires) : Nat := wires

def GateQueryProgram.rounds (p : GateQueryProgram lib Addr wires) : Nat := p.stages.length

def GateQueryProgram.schedule (p : GateQueryProgram lib Addr wires) : List Nat :=
  p.stages.map fun s => s.layout.width

def GateQueryProgram.widthAt (p : GateQueryProgram lib Addr wires) (t : Nat) : Nat :=
  (p.stages[t]?.map fun s => s.layout.width).getD 0

def GateQueryProgram.totalQueries (p : GateQueryProgram lib Addr wires) : Nat :=
  p.schedule.sum

def GateQueryProgram.maxWidth (p : GateQueryProgram lib Addr wires) : Nat :=
  p.schedule.foldr max 0

def GateQueryProgram.maxAddressBits (p : GateQueryProgram lib Addr wires) : Nat :=
  (p.stages.map fun s => s.layout.addressBits).foldr max 0

def GateQueryProgram.gateCount (p : GateQueryProgram lib Addr wires) : Nat :=
  p.prepare.length + (p.stages.map fun s => s.gates.length).sum

/-- Minimum spectator/workspace wire count preserved across all oracle stages. -/
def GateQueryProgram.workspaceWires (p : GateQueryProgram lib Addr wires) : Nat :=
  p.stages.foldr (fun s acc => min s.workspaceWires acc) wires

/-- Maximum spectator/workspace wire count across all oracle stages (or `wires` if none). -/
def GateQueryProgram.totalWorkspaceBound (p : GateQueryProgram lib Addr wires) : Nat :=
  match p.stages with
  | [] => wires
  | ss => (ss.map GateStage.workspaceWires).foldr max 0

def GateQueryProgram.read (p : GateQueryProgram lib Addr wires) (b : Bits wires) : Bool :=
  (p.output.map b).getD false

end Resources

section Semantics

variable {G Addr : Type} {lib : Library G} {wires : Nat}

noncomputable def GateStage.applyOracle (s : GateStage lib Addr wires) (f : Addr → Bool)
    (x : State wires) : State wires :=
  basisRelabel s.layout.basis.symm
    (basisPermutation (batchPermutation (f ∘ s.decode)) (basisRelabel s.layout.basis x))

/-- Phase-query interpretation of a stage: multiplies `|a, c, w⟩` by
`(-1)^{⨁_j c_j ∧ f (decode a_j)}`. -/
noncomputable def GateStage.applyPhaseOracle (s : GateStage lib Addr wires) (f : Addr → Bool)
    (x : State wires) : State wires :=
  let phase (b : Bits wires) : Bool :=
    let triple := s.layout.basis b
    responseParity (fun i => f (s.decode (triple.1 i))) triple.2.1
  phaseState phase x

noncomputable def GateQueryProgram.start (p : GateQueryProgram lib Addr wires) : State wires :=
  eval p.prepare (EuclideanSpace.single p.input 1)

noncomputable def runStages (stages : List (GateStage lib Addr wires)) (f : Addr → Bool)
    (x : State wires) : State wires :=
  stages.foldl (fun st s => eval s.gates (s.applyOracle f st)) x

noncomputable def runPhaseStages (stages : List (GateStage lib Addr wires)) (f : Addr → Bool)
    (x : State wires) : State wires :=
  stages.foldl (fun st s => eval s.gates (s.applyPhaseOracle f st)) x

noncomputable def GateQueryProgram.state (p : GateQueryProgram lib Addr wires)
    (f : Addr → Bool) : State wires :=
  runStages p.stages f p.start

noncomputable def GateQueryProgram.phaseStateFinal (p : GateQueryProgram lib Addr wires)
    (f : Addr → Bool) : State wires :=
  runPhaseStages p.stages f p.start

noncomputable def GateQueryProgram.acceptProb (p : GateQueryProgram lib Addr wires)
    (f : Addr → Bool) : ℝ :=
  eventProbability (fun b => p.read b = true) (p.state f)

noncomputable def GateQueryProgram.successProb (p : GateQueryProgram lib Addr wires)
    (f : Addr → Bool) (goal : Bool) : ℝ :=
  eventProbability (fun b => p.read b = goal) (p.state f)

noncomputable def GateQueryProgram.phaseSuccessProb (p : GateQueryProgram lib Addr wires)
    (f : Addr → Bool) (goal : Bool) : ℝ :=
  eventProbability (fun b => p.read b = goal) (p.phaseStateFinal f)

/-- Fixed-schedule worst-case success probability achievability in the gate model over `lib`. -/
def GateAchieves {S : Type} (lib : Library G) (answer : S → Addr → Bool) (goal : S → Bool)
    (width : Nat → Nat) (r : Nat) (p : ℝ) : Prop :=
  ∃ (wires : Nat) (prog : GateQueryProgram lib Addr wires),
    prog.rounds = r ∧ (∀ t < r, prog.widthAt t = width t) ∧
      ∀ s, p ≤ prog.successProb (answer s) (goal s)

end Semantics

section Transforms

variable {G G' Addr Addr' : Type} {lib : Library G} {lib' : Library G'} {wires wires' : Nat}

/-- Standard big-endian binary decoder into `Fin (a + 2)`, clamping out-of-range
indices to the constant-false dummy cut `Fin.last (a + 1)`. -/
def binaryCutDecode (a d : Nat) (bits : Bits d) : Fin (a + 2) :=
  ⟨min (a + 1) (binaryValue bits), Nat.lt_succ_of_le (min_le_left _ _)⟩

/-- Rekey oracle addresses without adding gates, wires, rounds, or queries. -/
def GateQueryProgram.rekey (p : GateQueryProgram lib Addr wires) (key : Addr → Addr') :
    GateQueryProgram lib Addr' wires where
  input := p.input
  prepare := p.prepare
  stages := p.stages.map fun s => ⟨s.layout, key ∘ s.decode, s.gates⟩
  output := p.output

/-- Embed a gate program into a wider register by padding trailing wires with `|0⟩`. -/
def GateQueryProgram.embed (h : wires ≤ wires') (p : GateQueryProgram lib Addr wires) :
    GateQueryProgram lib Addr wires' where
  input := padBits p.input
  prepare := embedGates h p.prepare
  stages := p.stages.map fun s => ⟨embedLayout h s.layout, s.decode, embedGates h s.gates⟩
  output := p.output.map fun i => ⟨i.val, lt_of_lt_of_le i.isLt h⟩

/-- Lift a gate program into the left side of `sumLib`. -/
def GateQueryProgram.mapLibLeft (lib₂ : Library G') (p : GateQueryProgram lib Addr wires) :
    GateQueryProgram (sumLib lib lib₂) Addr wires where
  input := p.input
  prepare := p.prepare.map liftLeftCall
  stages := p.stages.map fun s => ⟨s.layout, s.decode, s.gates.map liftLeftCall⟩
  output := p.output

/-- Lift a gate program into the right side of `sumLib`. -/
def GateQueryProgram.mapLibRight (lib₁ : Library G') (p : GateQueryProgram lib Addr wires) :
    GateQueryProgram (sumLib lib₁ lib) Addr wires where
  input := p.input
  prepare := p.prepare.map liftRightCall
  stages := p.stages.map fun s => ⟨s.layout, s.decode, s.gates.map liftRightCall⟩
  output := p.output

/-- Append `extra` gates to the final stage (or `prepare` when there are no stages). -/
def appendFinalGates {H : Type} {l : Library H} {w : Nat}
    (prepare : List (Call l w)) (stages : List (GateStage l Addr w)) (extra : List (Call l w)) :
    List (Call l w) × List (GateStage l Addr w) :=
  match stages with
  | [] => (prepare ++ extra, [])
  | [s] => (prepare, [{ s with gates := s.gates ++ extra }])
  | s :: rest =>
    let (_, rest') := appendFinalGates [] rest extra
    (prepare, s :: rest')

/-- Flip the readout bit using a single `X` gate (adding 1 fresh wire if `output = none`). -/
noncomputable def GateQueryProgram.flipOutput (p : GateQueryProgram lib Addr wires) :
    GateQueryProgram (sumLib lib elementaryLib) Addr (wires + 1) :=
  let base := (p.mapLibLeft elementaryLib).embed (Nat.le_succ wires)
  match base.output with
  | some i =>
    let pair := appendFinalGates base.prepare base.stages [liftRightCall (mkX i)]
    { base with prepare := pair.1, stages := pair.2 }
  | none =>
    let out : Fin (wires + 1) := ⟨wires, Nat.lt_succ_self wires⟩
    let pair := appendFinalGates base.prepare base.stages [liftRightCall (mkX out)]
    { base with prepare := pair.1, stages := pair.2, output := some out }

/-- Normalize the initial computational-basis state to all-zeros using at most `wires` `X` gates. -/
noncomputable def GateQueryProgram.withZeroInput (p : GateQueryProgram lib Addr wires) :
    GateQueryProgram (sumLib lib elementaryLib) Addr wires :=
  let base := p.mapLibLeft elementaryLib
  let initGates := (setConstBits id p.input).map liftRightCall
  { base with input := fun _ => false, prepare := initGates ++ base.prepare }

/-- All finite-arity complex-linear isometries as a single ambient gate library. -/
abbrev AllUnitaryGate := Σ k : Nat, (State k →ₗᵢ[ℂ] State k)

/-- The universal finite-arity unitary gate library. -/
def allUnitaryLib : Library AllUnitaryGate where
  arity g := g.1
  action g := g.2

/-- Hadamard layer applied to every response (target) wire of a layout `l`. -/
def targetHadamards {w : Nat} (l : Layout w) : List (Call elementaryLib w) :=
  List.ofFn fun i : Fin l.width =>
    mkH (l.order ⟨l.width * l.addressBits + i.val,
      lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) l.fits⟩)

/-- Helper interleaving `pre s` before each stage and `post s` after each stage's oracle. -/
def wrapStageOracles {H : Type} {l : Library H} {w : Nat}
    (pre post : GateStage l Addr w → List (Call l w)) :
    List (GateStage l Addr w) → List (Call l w) × List (GateStage l Addr w)
  | [] => ([], [])
  | [s] => (pre s, [{ s with gates := post s ++ s.gates }])
  | s :: rest =>
    let (nextPre, rest') := wrapStageOracles pre post rest
    (pre s, { s with gates := post s ++ s.gates ++ nextPre } :: rest')

/-- Conjugate every stage's oracle by `H` on its `width` response wires, converting
between bit-query and phase-query execution with `2 * totalQueries` extra `H` gates
and `0` extra wires or rounds. -/
noncomputable def GateQueryProgram.conjugateResponseHadamards (p : GateQueryProgram lib Addr wires) :
    GateQueryProgram (sumLib lib elementaryLib) Addr wires :=
  let base := p.mapLibLeft elementaryLib
  let wrap (s : GateStage (sumLib lib elementaryLib) Addr wires) :=
    (targetHadamards s.layout).map liftRightCall
  let (firstPre, stages') := wrapStageOracles wrap wrap base.stages
  { base with prepare := base.prepare ++ firstPre, stages := stages' }

end Transforms

end NPOracle.QuantumQuery.GateCompile
