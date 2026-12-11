import Theoretical.Machines.Circuits.CircuitWorkModel
import Theoretical.Machines.Circuits.UnboundedFormula

namespace NPOracle.BoolFormula

theorem evalWithWork_eq {α : Type} (x : α → Bool) (p : BoolFormula α) :
    p.evalWithWork x = (p.eval x, p.size) := by
  induction p <;> simp [evalWithWork, eval, size, *] <;> rfl

theorem folded_sizes {α : Type} (xs : List (BoolFormula α)) :
    (all xs).size = 1 + ((xs.map fun p => 1 + p.size).sum) ∧
    (any xs).size = 1 + ((xs.map fun p => 1 + p.size).sum) := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    change 1 + p.size + (all ps).size = 1 + (1 + p.size + ((ps.map fun p => 1 + p.size).sum)) ∧
      1 + p.size + (any ps).size = 1 + (1 + p.size + ((ps.map fun p => 1 + p.size).sum))
    omega

end NPOracle.BoolFormula

namespace NPOracle.UnboundedFormula

private theorem sum_scaled_le {α : Type} (xs : List α) (f g : α → Nat) (k : Nat)
    (h : ∀ i, f i ≤ k * g i) : (xs.map f).sum ≤ k * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (h a) ih

theorem lower_size {α : Type} (p : UnboundedFormula α) : p.lower.size + 1 ≤ 3 * p.size := by
  induction p with
  | literal b => change 2 ≤ 3; decide
  | input i => change 2 ≤ 3; decide
  | neg p ih => simp only [lower, size, BoolFormula.size]; omega
  | @all n f ih | @any n f ih =>
    have h := sum_scaled_le (List.finRange n) (fun i => 1 + (f i).lower.size) (fun i => (f i).size) 3
      (fun i => by simpa only [Nat.add_comm 1] using ih i)
    simp only [lower, (BoolFormula.folded_sizes _).1, (BoolFormula.folded_sizes _).2,
      List.map_map, Function.comp_def, size, Nat.mul_add]
    omega

theorem size_le_lower_size {α : Type} (p : UnboundedFormula α) : p.size ≤ p.lower.size := by
  induction p with
  | literal _ | input _ => exact le_rfl
  | neg p ih => exact Nat.add_le_add_left ih 1
  | @all n f ih | @any n f ih =>
    have h := sum_scaled_le (List.finRange n) (fun i => (f i).size)
      (fun i => 1 + (f i).lower.size) 1 (fun i => by
        rw [Nat.one_mul]
        exact (ih i).trans (Nat.le_add_left _ _))
    simp only [lower, (BoolFormula.folded_sizes _).1, (BoolFormula.folded_sizes _).2,
      List.map_map, Function.comp_def, size, Nat.one_mul] at h ⊢
    omega

end NPOracle.UnboundedFormula

namespace NPOracle.BooleanCircuit

variable {n : Nat}

private theorem valuesWithWork_eq (C : BooleanCircuit n) (x : Transcript n) (k : Nat) (h : k ≤ C.gateCount) :
    C.valuesWithWork x k h = (C.values x k h,
      ((List.finRange k).map fun i => (C.gate ⟨i.val, i.isLt.trans_le h⟩).lower.size).sum) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [valuesWithWork, values, ih, BoolFormula.evalWithWork_eq, List.finRange_succ_last,
      List.map_append, List.map_map, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
      Nat.add_zero, Function.comp_def, Fin.val_castSucc, Fin.val_last]
    rfl

theorem evalWithWork_correct (C : BooleanCircuit n) (x : Transcript n) : (C.evalWithWork x).1 = C.eval x := by
  simp only [evalWithWork, valuesWithWork_eq, eval]

theorem evalWithWork_bound (C : BooleanCircuit n) (x : Transcript n) :
    (C.evalWithWork x).2 ≤ 3 * C.formulaNodes := by
  simp only [evalWithWork, valuesWithWork_eq, formulaNodes]
  change ((List.finRange C.gateCount).map fun i => (C.gate i).lower.size).sum ≤ _
  generalize List.finRange C.gateCount = ids
  induction ids with
  | nil => simp
  | cons i ids ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    have h := UnboundedFormula.lower_size (C.gate i)
    omega

end NPOracle.BooleanCircuit
