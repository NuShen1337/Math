import Theoretical.Hierarchy.Toda.TodaCountCircuit
import Theoretical.Rank.ActualRankEncoding

namespace NPOracle.TodaCountLift

open UnboundedFormula BinaryResidue ActualRankEncoding ThresholdEncoding

private theorem expanded_step_nodes {α : Type} {outer leaf : Nat} (verify : UnboundedFormula (Fin (outer + leaf)))
    (outerWires : Fin outer → α) (t bound : Nat)
    (hb : ∀ wires, (expandedFormula verify outerWires t wires).size ≤ bound)
    (wires : Fin (reservedBits leaf (t + 1)) → α) :
    (expandedFormula verify outerWires (t + 1) wires).size ≤ 4 * bound + 2 * reservedBits leaf t + 14 := by
  let child (i : Fin 4) (j : Fin (reservedBits leaf t)) := wires (finSumFinEquiv (.inr (finProdFinEquiv (i, j))))
  have hfirst := size_all_le (fun i : Fin 3 => expandedFormula verify outerWires t (child i.castSucc))
    bound (fun i => hb (child i.castSucc))
  have hlast := hb (child (Fin.last 3))
  have hblank := size_all_le (fun i => neg (input (child (Fin.last 3) i))) 2 (fun _ => le_rfl)
  rw [expandedFormula]
  simp only [size_both, size_select, size_neg, size_input]
  change 1 + ((all (fun i : Fin 3 => expandedFormula verify outerWires t (child i.castSucc))).size +
      (4 + 2 * 1 + (1 + ((1 + (1 + (1 + 1))) + (expandedFormula verify outerWires t (child (Fin.last 3))).size)) +
        (all (fun i => neg (input (child (Fin.last 3) i)))).size)) ≤ _
  omega

private theorem reservation_power (leaf levels : Nat) : reservedBits leaf levels + 1 = 4 ^ levels * (leaf + 1) := by
  induction levels with
  | zero => simp [reservedBits]
  | succ levels ih =>
    rw [reservedBits, pow_succ, Nat.mul_comm (4 ^ levels) 4, Nat.mul_assoc, ← ih]
    omega

theorem expanded_formula_node_bound {α : Type} {outer leaf : Nat} (verify : UnboundedFormula (Fin (outer + leaf)))
    (outerWires : Fin outer → α) (levels : Nat) (wires : Fin (reservedBits leaf levels) → α) :
    (expandedFormula verify outerWires levels wires).size ≤
      (verify.size + levels * (2 * (leaf + 1) + 14)) * 4 ^ levels := by
  induction levels with
  | zero => simp only [expandedFormula, rename_inputs_size, Nat.zero_mul, Nat.add_zero, pow_zero, Nat.mul_one, le_refl]
  | succ levels ih =>
    let cost := 2 * (leaf + 1) + 14
    let bound := (verify.size + levels * cost) * 4 ^ levels
    have hp := reservation_power leaf levels
    have hc : 2 * reservedBits leaf levels + 14 ≤ cost * 4 ^ levels := by
      calc
        _ ≤ 2 * (4 ^ levels * (leaf + 1)) + 14 * (4 ^ levels) := Nat.add_le_add
          (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide)))
        _ = _ := by dsimp [cost]; ring
    calc
      _ ≤ 4 * bound + 2 * reservedBits leaf levels + 14 := expanded_step_nodes verify outerWires levels bound ih wires
      _ ≤ 4 * bound + 4 * (cost * 4 ^ levels) := by
        have hc' := hc.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
        omega
      _ = _ := by dsimp only [bound, cost]; rw [pow_succ]; ring

/-- Both output arity and serialized query length are polynomial in the
outer/inner witness lengths and the original verifier formula size. -/
theorem count_word_polynomial_size {outer leaf : Nat} (verify : UnboundedFormula (Fin (outer + leaf))) :
    let t := Nat.log 2 outer + 1
    let scale := (2 * (outer + 1)) ^ 2
    let arity := outer + scale * (leaf + 1)
    let nodeBound := (verify.size + (outer + 1) * (2 * (leaf + 1) + 14)) * scale
    (countWord verify t).length ≤ 2 * arity + 4 + (5 + arity) * nodeBound := by
  let t := Nat.log 2 outer + 1
  let scale := (2 * (outer + 1)) ^ 2
  let arity := outer + scale * (leaf + 1)
  let nodeBound := (verify.size + (outer + 1) * (2 * (leaf + 1) + 14)) * scale
  let p : UnboundedFormula (Fin (outer + reservedBits leaf t)) :=
    expandedFormula verify (fun i => i.castAdd _) t (fun i => i.natAdd outer)
  have hpow : 4 ^ t ≤ scale := by
    rw [show (4 : Nat) = 2 ^ 2 by decide, ← pow_mul, Nat.mul_comm 2, pow_mul]
    have h := Nat.pow_log_le_add_one 2 outer
    exact Nat.pow_le_pow_left (by dsimp [t]; rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left 2 h) 2
  have hlevel : t ≤ outer + 1 := Nat.add_le_add_right (Nat.log_le_self 2 outer) 1
  have hnodes : p.size ≤ nodeBound := (expanded_formula_node_bound verify _ t _).trans
    (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlevel) _) hpow)
  have ha : outer + reservedBits leaf t ≤ arity := by
    have hr := reservation_polynomial leaf outer
    change reservedBits leaf t + 1 ≤ scale * (leaf + 1) at hr
    change outer + reservedBits leaf t ≤ outer + scale * (leaf + 1)
    omega
  have hl := (formula_lengths p).2
  have hform : (encodeFormula p).length ≤ (5 + arity) * nodeBound :=
    ((Nat.le_succ _).trans hl).trans (Nat.mul_le_mul (Nat.add_le_add_left ha 5) hnodes)
  change (encodeParityCircuit ⟨outer + reservedBits leaf t, BooleanCircuit.ofFormula p⟩).length ≤
    2 * arity + 4 + (5 + arity) * nodeBound
  simp only [encodeParityCircuit, List.length_append, unary_length, encodeOfFormula_length]
  omega

end NPOracle.TodaCountLift
