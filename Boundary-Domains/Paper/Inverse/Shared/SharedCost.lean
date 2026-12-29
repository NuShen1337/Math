import Theoretical.Inverse.Shared.ShiftCost
import Theoretical.Inverse.Shared.SharedUpper
import Theoretical.Inverse.Shared.PriceSum
import Paper.Inverse.Programs.CyclicDivision

/-! # A common strict cost with rational assignments at every sufficiently large multiple -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

theorem translated_rate (a : IntervalTest) {m k : ℕ} (hm : 0 < m)
    (ha : Isolates a (m*x-k)) (hl : 2 ≤ m*x-k) (hr : m*x-k < 3) :
    ∀ᶠ n : ℕ in atTop, ∀ F : Coeff,
      price F (divide (withUnits (shared a) k) m) (m*8*n) 0 ≤ x + 1/n := by
  filter_upwards [shared_rate a ha hl hr,eventually_gt_atTop 0] with n hn hp
  intro F
  have he := price_divided_build F (withUnits (shared a) k) (8*n) hm
    (le_refl (0:ℝ))
  rw [mul_zero,with_units_price _ _ _ (Nat.mul_pos (by decide) hp),← Nat.mul_assoc] at he
  refine he.trans ((div_le_iff₀ (by positivity : (0:ℝ) < m)).mpr ?_)
  have hh : (1:ℝ) ≤ m := by exact_mod_cast hm
  nlinarith [hn F,mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 1/n)]

theorem translated_cost (F : Coeff) (a : IntervalTest) {m k : ℕ} (hm : 0 < m)
    (ha : Isolates a (m*x-k)) (hl : 2 ≤ m*x-k) (hr : m*x-k < 3) :
    best F (divide (withUnits (shared a) k) m) 0 = x := by
  rw [strict_division _ _ hm,with_units_best,shared_best _ a ha hl hr,
    sub_add_cancel,mul_div_cancel_left₀ _ (by positivity)]

/-- Volume II, Theorem 4.2. One list works in every coefficient field.
At order k n the rational upper error is at most 1/n. -/
theorem shared_cost (hx : 0 ≤ x) (ha : IsAlgebraic ℚ x) :
    ∃ (V J : Type) (_ : Fintype V) (_ : Fintype J) (L : J → Expr V) (k : ℕ),
      0 < k ∧ (∀ F, best F L 0 = x) ∧
        ∀ᶠ n : ℕ in atTop, ∃ X : Table V (k*n), Feasible .rational X ∧
          (numerator L 0 X : ℝ)/(↑(k*n)) ≤ x + 1/n := by
  rcases hx.eq_or_lt with rfl | h
  · let L := fun _ : Unit => (Expr.const 0 : Expr Unit)
    refine ⟨Unit,Unit,inferInstance,inferInstance,L,1,one_pos,fun F => ?_,?_⟩
    · exact le_antisymm ((best_le _ _ _ one_pos).trans_eq (zero_price F 1 Unit))
        (best_nonneg _ _ _)
    · exact Eventually.of_forall fun n =>
        ⟨fun _ => 1,feasible_identity _ _,by simp [L,numerator,eval,badCount_at_zero]⟩
  obtain ⟨m,k,hm,hl,hr,hb⟩ := algebraic_shift h ha
  obtain ⟨a,ha'⟩ := isolating_test hb hl hr
  let L := divide (withUnits (shared a) k) m
  refine ⟨_,_,inferInstance,inferInstance,L,m*8,Nat.mul_pos hm (by decide),
    fun F => translated_cost F a hm ha' hl hr,?_⟩
  filter_upwards [translated_rate a hm ha' hl hr] with n hn
  obtain ⟨X,hX,hp⟩ := price_attained .rational L (m*8*n) 0
  exact ⟨X,hX,hp.trans_le (hn .rational)⟩

end BoundaryDomains.Program
