import Theoretical.Hierarchy.Field.BinarySumCheckFieldModel
import Theoretical.Hierarchy.Field.CompiledCoordinateChecker

open scoped BigOperators

namespace NPOracle.LocalArithmetization.BinarySumCheckField

open CoordinateCircuit

theorem card_upper (r D : Nat) : Fintype.card (Carrier r D) ≤ 2 * target r D := by
  have h := width_pos r D
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  rw [card_carrier, hj, pow_succ, Nat.mul_comm]
  apply Nat.mul_le_mul_left
  apply Nat.lt_size.mp
  change j < width r D
  omega

theorem nodes_injective (r D : Nat) : Function.Injective (nodes r D) := by
  intro a b hab
  apply Fin.ext
  have h := congrArg (fun x => ((centeredIndex r D) x).val) hab
  simp only [nodes, Equiv.apply_symm_apply] at h
  exact Nat.add_right_cancel h

theorem nodes_nonzero (r D : Nat) (j : Fin (D + 1)) : nodes r D j ≠ 0 := by
  intro h
  have h0 : ((centeredIndex r D) 0).val = 0 := by
    simp [centeredIndex]
  have hj := congrArg (fun x => ((centeredIndex r D) x).val) h
  simp only [nodes, Equiv.apply_symm_apply, h0] at hj
  omega

theorem circuitProver_complete (cs : List Constraint) (r : Nat)
    (candidate : ParityCircuitOracle)
    (honest : ∀ n (C : BooleanCircuit n), candidate n C =
      (((∑ v : Fin n → Bool, indicator (C.eval v = true) 1) % 2) == 1))
    (history : List (Carrier r (degreeBound cs))) (tape : Fin r → Carrier r (degreeBound cs)) :
    SumCheck.passes (traceValue cs) (circuitProver cs r history.length candidate) (degreeBound cs)
      history tape (SumCheck.partialSum (traceValue cs) history r) = true := by
  let D := degreeBound cs
  let b := basis r D
  exact compiled_checker_complete (elements r D) (fun x => by simp [elements]) (encoding r D) b
    (fun i => (b.coord i).toAddMonoidHom) (fun _ => rfl) cs (nodes r D) (nodes_injective r D)
    candidate honest history r tape

theorem circuitProver_sound (cs : List Constraint) (r : Nat) (candidate : ParityCircuitOracle)
    (history : List (Carrier r (degreeBound cs))) (claim : Carrier r (degreeBound cs))
    (hwrong : claim ≠ SumCheck.partialSum (traceValue cs) history r) :
    (∑ tape : Fin r → Carrier r (degreeBound cs), uniformPrior _ tape *
      ((indicator (SumCheck.passes (traceValue cs) (circuitProver cs r history.length candidate)
        (degreeBound cs) history tape claim = true) 1 : Nat) : ℝ)) ≤ 1 / 4 := by
  let D := degreeBound cs
  let b := basis r D
  refine (compiled_checker_sound (elements r D) (encoding r D) b
    (fun i => (b.coord i).toAddMonoidHom) cs (nodes r D) candidate history r claim hwrong).trans ?_
  have hp : 0 < (Fintype.card (Carrier r D) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hp).mpr
  have hn : 4 * r * D ≤ Fintype.card (Carrier r D) := by
    have bound := enough_elements r D
    unfold target at bound
    omega
  have hr : 4 * (r : ℝ) * (D : ℝ) ≤ (Fintype.card (Carrier r D) : ℝ) := by exact_mod_cast hn
  change (r : ℝ) * (D : ℝ) ≤ 1 / 4 * (Fintype.card (Carrier r D) : ℝ)
  linarith only [hr]

end NPOracle.LocalArithmetization.BinarySumCheckField
