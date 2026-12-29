import Theoretical.Bounds.HeightBase.RelativeHeight
import Theoretical.Bounds.Heights.ArithmeticCost

/-! # From the relative height of a tuple to the absolute logarithmic height -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Real NumberField Height Module Finset
open scoped NumberField Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]

open IntermediateField
open scoped IntermediateField

theorem absolute_degree (x : K) :
    NumberField.absLogHeight₁ x = logHeight₁ x / (finrank ℚ K : ℝ) := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  let : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
  let : NumberField ℚ⟮x⟯ := {}
  let : FiniteDimensional ℚ⟮x⟯ K := FiniteDimensional.right ℚ ℚ⟮x⟯ K
  have he := normalized_extension (L:=K) (AdjoinSimple.gen ℚ x)
  rw [absLogHeight₁,absMulHeight₁,dite_eq_left hx,log_rpow (mulHeight₁_pos _),mul_comm,
    ← div_eq_mul_inv]
  exact he.symm

theorem rational_height (q : ℚ) :
    NumberField.absLogHeight₁ q = log ↑(max q.num.natAbs q.den) := by
  rw [absolute_degree,Rat.logHeight₁_eq_log_max,finrank_self,Nat.cast_one,div_one]

theorem absolute_product {ι : Type} (s : Finset ι) (f : ι → K) :
    NumberField.absLogHeight₁ (∏ i ∈ s, f i) ≤ ∑ i ∈ s, NumberField.absLogHeight₁ (f i) := by
  simp only [absolute_degree,← Finset.sum_div]
  exact div_le_div_of_nonneg_right (logHeight₁_prod_le s f) (by positivity)

theorem absolute_embedding (φ : K →+* L) (x : K) :
    NumberField.absLogHeight₁ (φ x) = NumberField.absLogHeight₁ x := by
  let : Algebra K L := φ.toAlgebra
  let : FiniteDimensional K L := FiniteDimensional.right ℚ K L
  rw [absolute_degree,absolute_degree]
  exact normalized_extension (L:=L) x

theorem local_degree_bound (φ : K →+* ℂ) (x : K) :
    max 0 (-log ‖φ x‖) ≤ ((minpoly ℚ x).natDegree:ℝ) * absLogHeight₁ x ∧
    ((minpoly ℚ x).natDegree:ℝ) * absLogHeight₁ x ≤ (finrank ℚ K:ℝ) * absLogHeight₁ x := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  let : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
  let : NumberField ℚ⟮x⟯ := {}
  let a := AdjoinSimple.gen ℚ x
  have hk : 0 < (finrank ℚ ℚ⟮x⟯:ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hz : absLogHeight₁ x = logHeight₁ a / (finrank ℚ ℚ⟮x⟯:ℝ) :=
    (absolute_embedding (algebraMap ℚ⟮x⟯ K) a).trans (absolute_degree a)
  have ha : 0 ≤ logHeight₁ a := Real.log_nonneg (one_le_mulHeight₁ a)
  rw [← adjoin.finrank hx,hz]
  constructor
  · rw [mul_div_cancel₀ _ hk.ne']
    exact max_le ha (base_height a (φ.comp (algebraMap ℚ⟮x⟯ K)))
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (LinearMap.finrank_le_finrank_of_injective (f:=ℚ⟮x⟯.val.toLinearMap) ℚ⟮x⟯.val.injective))
      (div_nonneg ha hk.le)

end BoundaryDomains.Bounds.LogPotential
