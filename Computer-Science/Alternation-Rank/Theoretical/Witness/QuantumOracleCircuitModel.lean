import Theoretical.Quantum.QuantumGateCircuitModel
import Theoretical.Machines.Core.ClockedVerifierModel
import Theoretical.Witness.LayerTrialModel
import Theoretical.Machines.Core.ThresholdEncodingModel

namespace NPOracle.OracleDiagonal.QuantumOracleCircuit

open QuantumQuery.GateCircuit

structure Layout (wires : Nat) where
  width : Nat
  addressBits : Nat
  fits : width * addressBits + width ≤ wires
  order : Equiv.Perm (Fin wires)

def Lane.splitAddress (width addressBits : Nat) :
    Bits (width * addressBits) ≃ (Fin width → Bits addressBits) where
  toFun bits i j := bits (finProdFinEquiv (i, j))
  invFun fields i := fields (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  left_inv bits := by
    funext i
    exact congrArg bits (finProdFinEquiv.apply_symm_apply i)
  right_inv fields := by funext i j; simp

def Layout.basis {wires : Nat} (l : Layout wires) :
    Bits wires ≃ BatchBasis (Bits l.addressBits) (Bits (wires - (l.width * l.addressBits + l.width))) l.width :=
  (wireLayout l.fits l.order).trans
    ((Equiv.prodCongr
        ((Fin.appendEquiv (l.width * l.addressBits) l.width).symm.trans
          (Equiv.prodCongr (Lane.splitAddress l.width l.addressBits) (Equiv.refl (Bits l.width))))
        (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

def decodeAddress {n : Nat} (bits : Bits n) : Word :=
  match ThresholdEncoding.readUnary (List.ofFn bits) with
  | none => []
  | some (length, payload) => payload.take (min length n)

inductive QueryKind (V : Type) where
  | direct
  | verifier (code : V)

/-- A single interpreter, fixed for the circuit family, interprets
the finitely described verifier selected by an oracle batch. -/
structure VerifierLibrary (V C : Type) where
  step : V → ClockedVerifier.Program C
  initial : V → Word → C
  time : V → Nat → Nat
  space : V → Nat → Nat

variable {G V C : Type} {library : Library G} {wires : Nat}

structure Stage (library : Library G) (V : Type) (wires : Nat) where
  layout : Layout wires
  kind : QueryKind V
  gates : List (Call library wires)

def Stage.direct (s : Stage library V wires) : Bool :=
  match s.kind with
  | .direct => true
  | .verifier _ => false

def Stage.budget (verifiers : VerifierLibrary V C) (s : Stage library V wires) : Nat :=
  match s.kind with
  | .direct => 1
  | .verifier code => verifiers.time code s.layout.addressBits

def Stage.clock (verifiers : VerifierLibrary V C) (s : Stage library V wires) : Nat :=
  match s.kind with
  | .direct => s.layout.addressBits
  | .verifier code => verifiers.space code s.layout.addressBits

def Stage.question (verifiers : VerifierLibrary V C) (s : Stage library V wires)
    (bits : Bits s.layout.addressBits) : LayerQuery :=
  let word := decodeAddress bits
  match s.kind with
  | .direct => .member word
  | .verifier code =>
    ClockedVerifier.query (verifiers.step code) (verifiers.time code s.layout.addressBits)
      (verifiers.space code s.layout.addressBits) (verifiers.initial code word)

def Stage.empty : Stage library V wires :=
  ⟨⟨0, 0, Nat.zero_le _, Equiv.refl _⟩, .direct, []⟩

structure Program (library : Library G) (V : Type) (wires : Nat) where
  input : Bits wires
  prepare : List (Call library wires)
  stages : List (Stage library V wires)
  output : Option (Fin wires)

def Program.stage (p : Program library V wires) (t : Nat) : Stage library V wires :=
  p.stages[t]?.getD Stage.empty

def Program.read (p : Program library V wires) (bits : Bits wires) : Bool :=
  (p.output.map bits).getD false

def Program.gateCount (p : Program library V wires) : Nat :=
  p.prepare.length + (p.stages.map (fun s => s.gates.length)).sum

def Program.paidRounds (p : Program library V wires) : Nat :=
  ((Finset.range p.stages.length).filter fun t =>
    (p.stage t).direct = false ∧ 0 < (p.stage t).layout.width).card

def Program.clock (verifiers : VerifierLibrary V C) (p : Program library V wires) : Nat :=
  (Finset.range p.stages.length).sup (fun t => (p.stage t).clock verifiers)

noncomputable def Program.start (p : Program library V wires) : State wires :=
  eval p.prepare (EuclideanSpace.single p.input 1)

noncomputable def Stage.applyOracle (verifiers : VerifierLibrary V C) (s : Stage library V wires)
    (O : Oracle) (x : State wires) : State wires :=
  let f := fun a => (s.question verifiers a).answer O
  basisRelabel s.layout.basis.symm
    (basisPermutation (batchPermutation f) (basisRelabel s.layout.basis x))

noncomputable def Program.state (verifiers : VerifierLibrary V C) (p : Program library V wires)
    (t : Nat) (O : Oracle) : State wires :=
  runPrefix (fun i oracle x =>
    let s := p.stage i
    eval s.gates (s.applyOracle verifiers oracle x)) (fun _ => p.start) t O

noncomputable def Program.score (verifiers : VerifierLibrary V C) (p : Program library V wires)
    (q : Nat) (O : Oracle) : ℝ :=
  eventProbability (fun b => p.read b = orderedLayerLabel q O) (p.state verifiers p.stages.length O)

end NPOracle.OracleDiagonal.QuantumOracleCircuit
