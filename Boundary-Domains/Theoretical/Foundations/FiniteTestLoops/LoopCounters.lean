import Statement.Foundations.FiniteTestLoops.LoopCost

/-! # Bounds for registers and gate outputs -/

noncomputable section
namespace BoundaryDomains.Bounded

open scoped Classical

variable {A B C D : Type}

theorem Tape.push_mass (s : Tape) (j : ℕ) : (s.push j).mass = s.mass + j + 1 := by
  simp only [Tape.mass,Tape.push,List.length_cons,List.sum_cons]
  omega

theorem stack_value (l : List ℕ) (j : ℕ) : l[j]?.getD 0 ≤ l.sum := by
  induction l generalizing j with
  | nil => simp
  | cons a l ih =>
    cases j
    · simp
    · simpa using (ih _).trans (Nat.le_add_left l.sum a)

theorem Tape.slot_bound (s : Tape) (j : ℕ) : s.atSlot j ≤ s.mass :=
  (stack_value s.stack j).trans (Nat.le_add_left _ _)

theorem bool_small (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem mono_cube {x y : ℕ} (h : x ≤ y) : x ≤ y^3 :=
  h.trans (Nat.le_self_pow (by decide) _)

theorem Op.limit (o : Op) (x y : ℕ) : o.apply x y ≤ (x+y+1)^3 := by
  have hx := mono_cube (show x ≤ x+y+1 by omega)
  have ho := mono_cube (show 1 ≤ x+y+1 by omega)
  cases o with
  | add => exact mono_cube (Nat.le_succ _)
  | sub => exact (Nat.sub_le _ _).trans hx
  | mul =>
    have h : x*y ≤ (x+y+1)*(x+y+1) := Nat.mul_le_mul (by omega) (by omega)
    rw [show 3 = 2+1 by decide,pow_succ,sq]
    exact h.trans (Nat.le_mul_of_pos_right _ (by omega))
  | quot => exact (Nat.div_le_self _ _).trans hx
  | rem => exact (Nat.mod_le _ _).trans hx
  | same | lt => rw [Op.apply]; split <;> omega
  | bit => exact (bool_small _).trans ho
  | width => exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans hx

end BoundaryDomains.Bounded
