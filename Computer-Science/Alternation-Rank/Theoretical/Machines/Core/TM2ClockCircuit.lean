import Theoretical.Machines.Core.TM2ClockCircuitModel
import Theoretical.Machines.Core.BoundedTM2
import Theoretical.Machines.Core.TM2TransitionFormula
import Theoretical.Machines.Core.TM2FormulaSize
import Theoretical.Witness.LayeredBooleanCircuit

namespace NPOracle.BoundedTM2

open Turing StateTransition

variable {K Λ σ V : Type} {Γ : K → Type} {cap : Nat}
variable [DecidableEq K] [Enumeration K] [Enumeration σ] [DecidableEq σ] [Enumeration Λ] [DecidableEq Λ]
  [∀ k, Enumeration (Γ k)] [∀ k, DecidableEq (Γ k)]

omit [DecidableEq K] [Enumeration K] [Enumeration σ] [Enumeration Λ] [∀ k, Enumeration (Γ k)] in
theorem indexed_form_rep {formula : ConfigurationFormula Γ Λ σ cap V} {input : V → Bool}
    {state : Configuration Γ Λ σ cap} (h : formula.Represents input state) (slot : ConfigurationBit Γ Λ σ cap) :
    (indexedForm formula slot).eval input = indexedBit state slot := by
  rcases slot with l | r | ⟨k, i, b⟩
  · exact h.1 l
  · exact h.2.1 r
  · exact h.2.2 k i b

private theorem state_inputs_rep {state : Configuration Γ Λ σ cap}
    {values : Fin (enumerateBits Γ Λ σ cap).length → Bool}
    (h : ∀ j, values j = indexedBit state (bitAt j)) : (stateInputs cap).Represents values state := by
  refine ⟨fun l => ?_, fun r => ?_, fun k i b => ?_⟩
  · simpa only [bit_at_address, indexedBit, stateInputs, UnboundedFormula.eval_input] using h (bitAddress (.inl l))
  · simpa only [bit_at_address, indexedBit, stateInputs, UnboundedFormula.eval_input] using h (bitAddress (.inr (.inl r)))
  · simpa only [bit_at_address, indexedBit, stateInputs, UnboundedFormula.eval_input] using h (bitAddress (.inr (.inr ⟨k, i, b⟩)))

theorem clock_circuit_eval_cells {n : Nat} (code : Λ → TM2.Stmt Γ Λ σ) (ticks : Nat)
    (initial : ConfigurationFormula Γ Λ σ cap (Fin n)) (start : Configuration Γ Λ σ cap) (input : Transcript n)
    (h : initial.Represents input start) (output : ConfigurationBit Γ Λ σ cap) :
    (clockCircuit code ticks initial output).eval input = indexedBit ((stepCells code)^[ticks] start) output := by
  let initFormula (j : Fin (enumerateBits Γ Λ σ cap).length) := indexedForm initial (bitAt j)
  let values := LayeredBooleanCircuit.evaluateLayers initFormula (stepRules code) input
  have hrow (t : Nat) : ∀ j, values t j = indexedBit ((stepCells code)^[t] start) (bitAt j) := by
    induction t with
    | zero => exact fun j => indexed_form_rep h (bitAt j)
    | succ t ih =>
      have hinput := state_inputs_rep ih
      have hupdate := compile_step_correct code hinput
      intro j
      rw [Function.iterate_succ_apply']
      exact indexed_form_rep hupdate (bitAt j)
  have hout := hrow ticks (bitAddress output)
  rw [bit_at_address] at hout
  exact (LayeredBooleanCircuit.circuit_eval ticks initFormula (stepRules code) (bitAddress output) input).trans hout

omit [DecidableEq K] [DecidableEq σ] [DecidableEq Λ] [∀ k, DecidableEq (Γ k)] in
theorem enumerate_bits_length : (enumerateBits Γ Λ σ cap).length =
    (Enumeration.entries (A := Option Λ)).length + (Enumeration.entries (A := σ)).length +
      cap * ((Enumeration.entries (A := K)).map fun k => (Enumeration.entries (A := Option (Γ k))).length).sum := by
  unfold enumerateBits
  simp only [List.length_append, List.length_map, List.length_flatMap]
  congr 1
  induction Enumeration.entries (A := K) with
  | nil => simp
  | cons k tail ih =>
    simp only [List.length_finRange, List.map_const', List.sum_replicate_nat] at ih ⊢
    simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]

omit [DecidableEq K] [Enumeration K] [Enumeration σ] [DecidableEq σ] [Enumeration Λ] [DecidableEq Λ]
  [∀ k, Enumeration (Γ k)] [∀ k, DecidableEq (Γ k)] in
theorem indexed_form_size {fm : ConfigurationFormula Γ Λ σ cap V} {size : Nat}
    (h : fm.SizeBound size) (bit : ConfigurationBit Γ Λ σ cap) : (indexedForm fm bit).size ≤ size := by
  rcases bit with l | r | ⟨k, i, b⟩
  · exact h.1 l
  · exact h.2.1 r
  · exact h.2.2 k i b

theorem clock_circuit_size {n : Nat} (code : Λ → TM2.Stmt Γ Λ σ) (ticks : Nat)
    (initial : ConfigurationFormula Γ Λ σ cap (Fin n)) (initialSize : Nat) (h : initial.SizeBound initialSize)
    (output : ConfigurationBit Γ Λ σ cap) :
    (clockCircuit code ticks initial output).formulaNodes ≤
      (ticks + 1) * (enumerateBits Γ Λ σ cap).length * max initialSize (stepSizeBound code 1) := by
  have hl : (stateInputs (Γ := Γ) (Λ := Λ) (σ := σ) cap).SizeBound 1 := ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ _ _ => le_rfl⟩
  have hs := compile_step_size code (stateInputs cap) 1 le_rfl hl
  exact LayeredBooleanCircuit.circuit_formula_nodes_le ticks (fun j => indexedForm initial (bitAt j)) (stepRules code)
    (bitAddress output) _ (fun j => (indexed_form_size h (bitAt j)).trans (le_max_left _ _))
    (fun j => (indexed_form_size hs (bitAt j)).trans (le_max_right _ _))

/-- The circuit reads a designated bit of an actual halted computation.
The layers, width and gate formulas are fixed before the input is supplied. -/
theorem clock_circuit_eval_timed (machine : FinTM2) [Enumeration machine.K] [Enumeration machine.Λ] [Enumeration machine.σ]
    [DecidableEq machine.Λ] [DecidableEq machine.σ] [∀ k, Enumeration (machine.Γ k)] [∀ k, DecidableEq (machine.Γ k)]
    {n cap ticks : Nat} (initial : ConfigurationFormula machine.Γ machine.Λ machine.σ cap (Fin n))
    (input : Transcript n) (start finish : machine.Cfg) (limit : Nat) (hc : 0 < cap)
    (hspace : limit + ticks * machinePushBound machine ≤ cap) (hs : ∀ k, (start.stk k).length ≤ limit)
    (hinit : initial.Represents input (encode cap start)) (halt : finish.l = none)
    (run : EvalsToInTime machine.step start (some finish) ticks) (output : ConfigurationBit machine.Γ machine.Λ machine.σ cap) :
    (clockCircuit machine.m ticks initial output).eval input = indexedBit (encode cap finish) output := by
  rw [clock_circuit_eval_cells _ _ _ _ _ hinit, simulate_clock machine start limit ticks cap hc hspace hs,
    run_at_fixed_clock machine run halt]

end NPOracle.BoundedTM2
