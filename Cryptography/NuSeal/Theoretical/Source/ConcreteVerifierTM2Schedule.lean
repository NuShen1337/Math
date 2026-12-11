import Theoretical.Source.ConcreteVerifierTM2
import Theoretical.Circuits.MachineExecution
import Theoretical.Encryption.WrapperResourcesSchedule

set_option backward.isDefEq.respectTransparency false

/-! # A genuine TM2 relation-verification leaf for the original schedule

Only completed runs of the actual finite-alphabet machine are accepted as
macro transitions. Neither the result nor a caller-supplied clock is built into
that relation. Both are derived from deterministic execution and the proved
flat-tape algorithm. Other wrapper leaves and controller implementations remain
separate obligations.
-/
namespace NuSeal.ConcreteVerifierTM2
open KEStatementEncoding NandArithmetic

/-- The exact raw verifier executes, including serialized-code loading/cleanup. -/
theorem raw_relation_run (p : Layout) (κ : Nat) (bits : StatementBits κ)
    (w : KEWitnessEncoding.Witness p.coefficients p.radius) :
    NandTM2.run (NandTM2.totalClock (KERelationCircuit.relationCircuit p κ))
      (Turing.initList NandTM2.machine (NandTM2.encodeInput
        (KERelationCircuit.relationCircuit p κ) (KERelationCircuit.rawInputs p bits w))) =
      some (Turing.haltList NandTM2.machine [rawR_KE p bits w]) := by
  simpa [List.ofFn_succ, KERelationCircuit.relationCircuit_eval] using
    NandTM2.circuit_run (KERelationCircuit.relationCircuit p κ) (KERelationCircuit.rawInputs p bits w)

/-- Every completed actual run has precisely the certified time and Boolean answer. -/
theorem raw_relation_completed (p : Layout) (κ : Nat) (bits : StatementBits κ)
    (w : KEWitnessEncoding.Witness p.coefficients p.radius) (time : Nat) (out : List Bool)
    (h : NandTM2.run time (Turing.initList NandTM2.machine (NandTM2.encodeInput
      (KERelationCircuit.relationCircuit p κ) (KERelationCircuit.rawInputs p bits w))) =
      some (Turing.haltList NandTM2.machine out)) :
    time = NandTM2.totalClock (KERelationCircuit.relationCircuit p κ) ∧ out = [rawR_KE p bits w] := by
  have he := MachineExecution.run_terminal_unique NandTM2.step h (raw_relation_run p κ bits w)
    (by rfl) (by rfl)
  refine ⟨he.1,?_⟩
  have ho := congrArg (fun s : NandTM2.Cfg => s.stk .output) he.2
  simpa only [NandTM2.halt_eq, NandTM2.cfg, NandTM2.tapes_output] using ho

/-- Public and data-independent clock derived from actual serialized length. -/
def relationClock (p : Layout) (κ : Nat) : Nat :=
  18 * (KERelationCircuit.inputs p κ +
    (NandMachine.circuitBits (KERelationCircuit.relationCircuit p κ)).length)^2

/-- Any actually halted output is allowed; functional correctness is derived,
not used to restrict the semantic execution relation. -/
def RelationStep (p : Layout) (κ : Nat) :
    WrapperResources.Operation → NandTM2.Cfg → Nat → NandTM2.Cfg → Prop :=
  fun op s time s' => op = .relationVerify ∧
    ∃ bits : StatementBits κ, ∃ w : KEWitnessEncoding.Witness p.coefficients p.radius,
      ∃ out : List Bool,
      s = Turing.initList NandTM2.machine (NandTM2.encodeInput
        (KERelationCircuit.relationCircuit p κ) (KERelationCircuit.rawInputs p bits w)) ∧
      s' = Turing.haltList NandTM2.machine out ∧ NandTM2.run time s = some s'

/-- No caller supplies this leaf's clock inequality. -/
theorem relationStep_clock (p : Layout) (κ : Nat) (op : WrapperResources.Operation)
    (s : NandTM2.Cfg) (time : Nat) (s' : NandTM2.Cfg) (h : RelationStep p κ op s time s') :
    time ≤ relationClock p κ := by
  obtain ⟨_,bits,w,out,rfl,rfl,hrun⟩ := h
  rw [(raw_relation_completed p κ bits w time out hrun).1]
  simpa only [relationClock, NandTM2.encodeInput_length] using
    NandTM2.totalClock_le_encodedLength (KERelationCircuit.relationCircuit p κ)
      (KERelationCircuit.rawInputs p bits w)

/-- Actual standard-machine execution supplies the original schedule's leaf witness. -/
theorem relation_schedule_execution (p : Layout) (κ : Nat) (bits : StatementBits κ)
    (w : KEWitnessEncoding.Witness p.coefficients p.radius) :
    WrapperResources.Schedule.Executes (RelationStep p κ) (.call .relationVerify)
      (Turing.initList NandTM2.machine (NandTM2.encodeInput
        (KERelationCircuit.relationCircuit p κ) (KERelationCircuit.rawInputs p bits w)))
      (NandTM2.totalClock (KERelationCircuit.relationCircuit p κ))
      (Turing.haltList NandTM2.machine [rawR_KE p bits w]) :=
  .call ⟨rfl,bits,w,[rawR_KE p bits w],rfl,rfl,raw_relation_run p κ bits w⟩

end NuSeal.ConcreteVerifierTM2
