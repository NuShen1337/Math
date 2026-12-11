import Theoretical.Hierarchy.Toda.TodaStateWriter
import Theoretical.Hierarchy.Toda.TodaTraceGenerator

namespace NPOracle.TodaExistential.Timed

open BitEmit ThresholdEncoding BoundedTM2 LayeredBooleanCircuit

attribute [local instance] Verifier.stackEnum Verifier.labelEnum Verifier.regEnum Verifier.symbolEnum
  Verifier.labelEq Verifier.regEq Verifier.symbolEq

namespace Verifier

variable (V : Verifier)

/-- The ordinal of a gate determines its layer and the bit within that
layer. A transition reads its arguments from the preceding layer. -/
def clockGateCode {cap n : Nat} (initial : ConfigurationFormula V.tm.Γ V.tm.Λ V.tm.σ cap (Fin n))
    (i : Nat) : List Bool :=
  let width := V.slots cap
  let time := i / width
  let slot := i % width
  if time < 1 then ((rowCode 0 initial)[slot]?).getD []
  else ((rowCode (n + width * (time-1))
    (compileStep V.tm.m (stateInputs cap)))[slot]?).getD []

theorem clock_gate_at {cap n : Nat} (initial : ConfigurationFormula V.tm.Γ V.tm.Λ V.tm.σ cap (Fin n))
    (out : ConfigurationBit V.tm.Γ V.tm.Λ V.tm.σ cap) (ticks : Nat)
    (i : Fin (clockCircuit V.tm.m ticks initial out).gateCount) :
    V.clockGateCode initial i.val =
      encodeFormula ((clockCircuit V.tm.m ticks initial out).gate i) := by
  let width := V.slots cap
  change Fin ((ticks+1)*width) at i
  obtain ⟨⟨time,slot⟩, rfl⟩ := finProdFinEquiv.surjective i
  let init := fun j => indexedForm initial (bitAt j)
  let step := stepRules (cap := cap) V.tm.m
  let readout := bitAddress out
  change V.clockGateCode initial (gateIndex time slot).val =
    encodeFormula ((LayeredBooleanCircuit.circuit ticks init step readout).gate (gateIndex time slot))
  erw [circuit_gate_at init step readout slot time]
  have div : (gateIndex time slot).val / width = time.val := by
    change (slot.val + width * time.val) / width = time.val
    rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt slot.isLt), Nat.div_eq_of_lt slot.isLt, Nat.zero_add]
  have rem : (gateIndex time slot).val % width = slot.val := by
    change (slot.val + width * time.val) % width = slot.val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt slot.isLt]
  unfold clockGateCode
  dsimp only
  erw [div, rem]
  have hslot : slot.val < (enumerateBits V.tm.Γ V.tm.Λ V.tm.σ cap).length := slot.isLt
  simp only [rowCode, List.getElem?_map]
  erw [List.getElem?_eq_getElem hslot]
  change (if time.val < 1 then shiftCode 0 (init slot)
    else shiftCode (n + width * (time.val-1)) (step slot)) = encodeFormula (formulaAt init step slot time)
  refine Fin.cases ?_ (fun t => ?_) time
  · erw [formulaAt, Fin.cases_zero, ite_eq_left (by simp)]
    symm
    apply shiftCode_eq
    intro j
    simp
  · erw [formulaAt, Fin.cases_succ, ite_eq_right (by simp)]
    symm
    apply shiftCode_eq
    intro j
    change n + (j.val + width*t.val) = n + width*(t.val+1-1) + j.val
    rw [Nat.add_sub_cancel]
    omega

def gateCode (fixed : List Bool) (n ticks i : Nat) : List Bool :=
  V.clockGateCode (V.initial fixed n ticks) i

private theorem gate_at (fixed : List Bool) (n ticks : Nat) (i : Fin (V.circuit fixed n ticks).gateCount) :
    V.gateCode fixed n ticks i.val = encodeFormula ((V.circuit fixed n ticks).gate i) :=
  V.clock_gate_at (V.initial fixed n ticks) (V.readout fixed n ticks) ticks i

theorem gate_writer {fixed : List Bool → List Bool} {n ticks : List Bool → Nat}
    (hw : Writes id fixed) (hn : Counts id n) (ht : Counts id ticks) :
    GateWriter (fun w => V.circuit (fixed w) (n w) (ticks w)) := by
  let s := indexedWord (id : List Bool → List Bool)
  let cap (a : List Bool × Nat) := V.capacity (fixed a.1) (n a.1) (ticks a.1)
  have hc : Counts s cap :=
    (((hw.liftIndex.length.add hn.liftIndex).add
      (Counts.mul ht.liftIndex (Counts.constant _ (machinePushBound V.tm)))).add (Counts.constant _ 1))
  have pos (a) : 0 < cap a := Nat.succ_pos _
  have width := V.slots_count hc
  have time := (Counts.index id).div width
  have slot := (Counts.index id).mod width
  have base := Counts.add hn.liftIndex (width.mul (time.sub (Counts.constant _ 1)))
  have init := V.initial_writer hw.liftIndex hn.liftIndex (fun a => ticks a.1)
  have update := StateWriter.step hc pos V.tm.m (V.input_writer hc base)
  have gates := Writes.branch (time.lt (Counts.constant _ 1))
    ((init.access hc pos).get _ slot) ((update.access hc pos).get _ slot)
  obtain ⟨G,hG⟩ : Writes s (fun a => V.gateCode (fixed a.1) (n a.1) (ticks a.1) a.2) :=
    gates.eq (fun _ => by simp only [gateCode, clockGateCode, cap, decide_eq_true_eq])
  exact ⟨G, fun w i => (hG (w,i.val)).trans (V.gate_at _ _ _ i)⟩

end Verifier

theorem Description.gate_writer (D : Description) : GateWriter D.matrixAt := by
  apply D.verifier.gate_writer
  · exact Writes.from_function make_header id
  · unfold Counts
    simp only [Description.width, Description.prefixAt, Blocks.input_eq]
    exact (Writes.input id).length.eval _
  · exact (Writes.input id).length.eval _

theorem WitnessProblem.gate_writer (P : WitnessProblem) : GateWriter P.predicate :=
  P.description.gate_writer

theorem WitnessProblem.generators (P : WitnessProblem) : Computes P.satWord ∧ Computes P.countWord :=
  P.trace_generators P.gate_writer

theorem WitnessProblem.reductions (P : WitnessProblem) (h : P.Total) :
    ∃ S C : SATQueryCertificate.Generator, ∀ w : List Bool,
      (CircuitSATGeneratorTM.SAT (S.generate w) ↔ P.language w) ∧
      TodaCountLift.exactCount (C.generate w) = P.count w :=
  P.uniform_queries h P.gate_writer

theorem sat_reduction {L : List Bool → Prop} (hl : InNP L) :
    ∃ S : SATQueryCertificate.Generator, ∀ w, CircuitSATGeneratorTM.SAT (S.generate w) ↔ L w := by
  obtain ⟨P,hP,rfl⟩ := hl
  obtain ⟨S,_,h⟩ := P.reductions hP
  exact ⟨S, fun w => (h w).1⟩

theorem count_reduction {f : List Bool → Nat} (hf : InSharpP f) :
    ∃ C : SATQueryCertificate.Generator, ∀ w, TodaCountLift.exactCount (C.generate w) = f w := by
  obtain ⟨P,hP,rfl⟩ := hf
  obtain ⟨_,C,h⟩ := P.reductions hP
  exact ⟨C, fun w => (h w).2⟩

end NPOracle.TodaExistential.Timed
