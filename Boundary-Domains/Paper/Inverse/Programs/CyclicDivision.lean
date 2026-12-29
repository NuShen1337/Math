import Paper.Inverse.Programs.DivisionBuild

/-! # The cyclic division law at the strict and limiting readings -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {V W J : Type*} {d m : ℕ} {F : Coeff} {t : ℝ}
    {X : Table V d} {A : Table (V ⊕ Bool) d}
variable [Fintype V] [DecidableEq V] [Fintype J]

theorem best_divided_read (F : Coeff) (L : J → Expr V) (hm : 0 < m) (ht : 0 ≤ t) :
    best F L (commonScale L m*t) / m ≤ best F (divide L m) t := by
  refine le_best fun d hd => (div_le_iff₀ (by positivity : (0:ℝ)<m)).mpr ?_
  rw [mul_comm _ (m:ℝ)]
  exact (best_le F L (commonScale L m*t) hd).trans (price_divided_read F L d hm ht)

theorem best_divided_build (F : Coeff) (L : J → Expr V) (hm : 0 < m) (ht : 0 ≤ t) :
    best F (divide L m) (2*t) ≤ best F L t / m := by
  rw [le_div_iff₀ (by positivity : (0:ℝ)<m)]
  refine le_best fun d hd => ?_
  exact (le_div_iff₀ (by positivity : (0:ℝ)<m)).mp
    ((best_le _ _ _ (Nat.mul_pos hm hd)).trans (price_divided_build F L d hm ht))

theorem strict_division (F : Coeff) (L : J → Expr V) (hm : 0 < m) :
    best F (divide L m) 0 = best F L 0 / m := by
  apply le_antisymm
  · simpa only [mul_zero] using best_divided_build F L hm (le_refl 0)
  · simpa only [mul_zero] using best_divided_read F L hm (le_refl 0)

theorem limiting_division (F : Coeff) (L : J → Expr V) (hm : 0 < m) :
    limiting F (divide L m) = limiting F L / m := by
  have hm' : 0 < (m:ℝ) := by positivity
  apply le_antisymm
  · refine limiting_le fun u hu => ?_
    have ht := best_divided_build F L hm (show 0 ≤ u/2 by positivity)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
    exact ht.trans (div_le_div_of_nonneg_right (best_le_limiting _ _ (by positivity)) hm'.le)
  · rw [div_le_iff₀ hm']
    refine limiting_le fun u hu => ?_
    have hc : 0 < commonScale L m := zero_lt_one.trans_le (common_one _ _)
    have ht := best_divided_read F L hm (show 0 ≤ u/commonScale L m by positivity)
    rw [mul_div_cancel₀ _ hc.ne'] at ht
    exact (div_le_iff₀ hm').mp (ht.trans (best_le_limiting _ _ (by positivity)))

/-- Volume II, Lemma 3.1. The new list is generated from the input
expressions and m. The same list and scale work for every field. -/
theorem cyclic_division (L : J → Expr V) (hm : 0 < m) :
    1 ≤ commonScale L m ∧ ∀ F,
      (∀ d t, 0 ≤ t → price F L d (commonScale L m*t) ≤
          m * price F (divide L m) d t ∧
        price F (divide L m) (m*d) (2*t) ≤ price F L d t / m) ∧
      best F (divide L m) 0 = best F L 0 / m ∧
      limiting F (divide L m) = limiting F L / m := by
  exact ⟨common_one _ _, fun F => ⟨fun d _ ht =>
    ⟨price_divided_read F L d hm ht,price_divided_build F L d hm ht⟩,
    strict_division F L hm,limiting_division F L hm⟩⟩

end BoundaryDomains.Program
