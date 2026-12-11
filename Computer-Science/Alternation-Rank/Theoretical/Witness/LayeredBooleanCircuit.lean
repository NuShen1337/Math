import Theoretical.Witness.LayeredBooleanCircuitModel
import Theoretical.Machines.Circuits.BooleanCircuit
import Theoretical.Hierarchy.Field.ResidueInterpolationTM

namespace NPOracle.LayeredBooleanCircuit

open UnboundedFormula (rename_inputs_eval rename_inputs_size)

theorem circuit_gate_at {inputWidth width ticks : Nat} (initial : Fin width → UnboundedFormula (Fin inputWidth))
    (update : Fin width → UnboundedFormula (Fin width)) (output slot : Fin width) (t : Fin (ticks + 1)) :
    (circuit ticks initial update output).gate (gateIndex t slot) = formulaAt initial update slot t := by
  unfold circuit
  dsimp only
  apply eq_of_heq
  refine (cast_heq _ _).trans ?_
  unfold gateIndex
  rw [Equiv.symm_apply_apply]
  rfl

theorem circuit_eval {inputWidth width : Nat} (ticks : Nat) (initial : Fin width → UnboundedFormula (Fin inputWidth))
    (update : Fin width → UnboundedFormula (Fin width)) (output : Fin width) (input : Transcript inputWidth) :
    (circuit ticks initial update output).eval input = evaluateLayers initial update input ticks output := by
  let C := circuit ticks initial update output
  let value := C.values input C.gateCount le_rfl
  have hvalues : C.Runs input value := C.values_run input
  have hrow (t : Fin (ticks + 1)) (slot : Fin width) :
      value ((gateIndex t slot).natAdd inputWidth) = evaluateLayers initial update input t.val slot := by
    induction t using Fin.induction generalizing slot with
    | zero =>
      refine (hvalues.2 (gateIndex 0 slot)).trans ?_
      change ((circuit ticks initial update output).gate (gateIndex 0 slot)).eval _ = (initial slot).eval input
      rw [circuit_gate_at, formulaAt, Fin.cases_zero, rename_inputs_eval]
      congr
      funext i
      exact hvalues.1 i
    | succ t ih =>
      refine (hvalues.2 (gateIndex t.succ slot)).trans ?_
      change ((circuit ticks initial update output).gate (gateIndex t.succ slot)).eval _ =
        (update slot).eval (evaluateLayers initial update input t.val)
      rw [circuit_gate_at, formulaAt, Fin.cases_succ, rename_inputs_eval]
      congr
      funext i
      exact ih i
  exact hrow (Fin.last ticks) output

theorem all_gate_sizes {inputWidth width ticks : Nat} (initial : Fin width → UnboundedFormula (Fin inputWidth))
    (update : Fin width → UnboundedFormula (Fin width)) (output : Fin width) (bound : Nat)
    (hi : ∀ slot, (initial slot).size ≤ bound) (hu : ∀ slot, (update slot).size ≤ bound) :
    ∀ g, ((circuit ticks initial update output).gate g).size ≤ bound := by
  intro g
  obtain ⟨⟨t, slot⟩, rfl⟩ := finProdFinEquiv.surjective g
  change ((circuit ticks initial update output).gate (gateIndex t slot)).size ≤ bound
  rw [circuit_gate_at]
  refine Fin.cases ?_ (fun t => ?_) t
  · simpa only [formulaAt, Fin.cases_zero, rename_inputs_size] using hi slot
  · simpa only [formulaAt, Fin.cases_succ, rename_inputs_size] using hu slot

/-- Sharing the layer outputs keeps the total size linear in the number
of ticks, the block width, and the maximum size of an individual formula. -/
theorem circuit_formula_nodes_le {inputWidth width : Nat} (ticks : Nat)
    (initial : Fin width → UnboundedFormula (Fin inputWidth)) (update : Fin width → UnboundedFormula (Fin width))
    (output : Fin width) (bound : Nat) (hi : ∀ slot, (initial slot).size ≤ bound)
    (hu : ∀ slot, (update slot).size ≤ bound) :
    (circuit ticks initial update output).formulaNodes ≤ (ticks + 1) * width * bound := by
  let C := circuit ticks initial update output
  have hgate := all_gate_sizes (ticks := ticks) initial update output bound hi hu
  have hsum (gates : List (Fin C.gateCount)) : (gates.map fun i => (C.gate i).size).sum ≤ gates.length * bound := by
    induction gates with
    | nil => simp
    | cons head tail ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      exact (Nat.add_le_add (hgate head) ih).trans_eq (Nat.add_comm _ _)
  simpa only [BooleanCircuit.formulaNodes, List.length_finRange, C, circuit] using hsum (List.finRange C.gateCount)

end NPOracle.LayeredBooleanCircuit
