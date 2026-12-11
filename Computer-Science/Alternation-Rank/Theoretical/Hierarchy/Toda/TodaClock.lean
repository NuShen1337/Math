import Theoretical.Hierarchy.Toda.TodaClockModel
import Theoretical.Machines.Core.TM2ClockCircuit

namespace NPOracle.TodaExistential.Timed.Verifier

open Turing StateTransition BoundedTM2 UnboundedFormula
attribute [local instance] stackEnum labelEnum regEnum symbolEnum labelEq regEq symbolEq

variable (V : Verifier) {n : Nat}

private theorem input_cell_eval (fixed : List Bool) (x : Transcript n) (i : Nat) (z : Option (V.tm.Γ V.tm.k₀)) :
    (V.inputCell fixed n i z).eval x =
      decide (((fixed ++ List.ofFn x).map V.input.symm)[i]? = z) := by
  rw [List.getElem?_map, inputCell]
  split
  · rename_i hi
    rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
    rfl
  · rename_i hi
    rw [List.getElem?_append_right (Nat.le_of_not_gt hi)]
    split
    · rename_i hj
      rw [List.getElem?_eq_getElem (by simpa using hj), List.getElem_ofFn, eval_select, eval_input]
      cases x ⟨i - fixed.length, hj⟩ <;> rfl
    · rename_i hj
      rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hj)]
      rfl

private theorem initial_rep (fixed : List Bool) (x : Transcript n) (ticks : Nat) :
    (V.initial fixed n ticks).Represents x (BoundedTM2.encode _ (V.start fixed x)) := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
  intro k i z
  by_cases h : k = V.tm.k₀
  · subst k
    simpa [initial, start, initList, BoundedTM2.encode, encodeTape] using
      V.input_cell_eval fixed x i.val z
  · simp [initial, h, start, initList, BoundedTM2.encode, encodeTape]

private theorem initial_size (fixed : List Bool) (n ticks : Nat) :
    (V.initial fixed n ticks).SizeBound 8 := by
  refine ⟨fun _ => by simp [initial], fun _ => by simp [initial], ?_⟩
  intro k i z
  simp only [initial]
  split
  · unfold inputCell
    split
    · simp
    · split <;> simp [size_select]
  · simp

theorem circuit_eval (fixed : List Bool) (x : Transcript n) (ticks : Nat) (answer : Bool)
    (h : V.Runs ticks fixed x answer) : (V.circuit fixed n ticks).eval x = answer := by
  obtain ⟨d, ⟨run⟩, halt, out⟩ := h
  have hs (k : V.tm.K) : ((V.start fixed x).stk k).length ≤ fixed.length + n := by
    by_cases hk : k = V.tm.k₀
    · subst k
      simp [start, initList]
    · simp [start, initList, hk]
  have eq := clock_circuit_eval_timed V.tm (V.initial fixed n ticks) x (V.start fixed x) d
    (fixed.length + n) (Nat.succ_pos _) (Nat.le_succ _) hs (V.initial_rep fixed x ticks)
    halt run (V.readout fixed n ticks)
  rw [circuit, eq]
  simp [readout, indexedBit, BoundedTM2.encode, encodeTape, out]


theorem circuit_gates (fixed : List Bool) (n ticks : Nat) :
    (V.circuit fixed n ticks).gateCount =
      (ticks + 1) * (V.cellBase + V.capacity fixed n ticks * V.cellFactor) := by
  change (ticks + 1) * (enumerateBits V.tm.Γ V.tm.Λ V.tm.σ (V.capacity fixed n ticks)).length = _
  rw [enumerate_bits_length]
  rfl

theorem circuit_nodes (fixed : List Bool) (n ticks : Nat) :
    (V.circuit fixed n ticks).formulaNodes ≤ (V.circuit fixed n ticks).gateCount * V.gateMax :=
  clock_circuit_size V.tm.m ticks (V.initial fixed n ticks) 8
    (V.initial_size fixed n ticks) (V.readout fixed n ticks)

end NPOracle.TodaExistential.Timed.Verifier
