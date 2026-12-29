import Theoretical.Bounds.Heights.HeightEmbeddings

/-! # The entry degree in the two spectral prices -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Filter Real Topology
open scoped Classical

variable {x y s t : ℝ}

open NumberField Height Module

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
variable [Algebra K L] [FiniteDimensional K L] [Algebra K ℂ]

/-- Eigenvalues can be taken in any number field containing them all. -/
theorem product_height {n : ℕ} (z : K) (r : Fin n → L)
    (he : ∏ i, r i = algebraMap K L z) :
    -log ‖algebraMap K ℂ z‖ ≤
      (finrank ℚ K : ℝ) * ∑ i, logHeight₁ (r i) / (finrank ℚ L : ℝ) := by
  have hd : 0 < (finrank ℚ K:ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hb : 0 < (finrank K L:ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have h := extended_height (L := L) z
  rw [← he] at h
  have h' := h.trans (logHeight₁_prod_le _ r)
  rw [← finrank_mul_finrank ℚ K L,Nat.cast_mul,← Finset.sum_div,← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h' hd.le]

theorem price_one (a : Spectrum) (z : K)
    (hz : algebraMap K ℂ z = (pseudoDet a : ℂ)) :
    -log (pseudoDet a) ≤ logHeight₁ z := by
  have h := base_height z (algebraMap K ℂ)
  rw [hz,Complex.norm_real,Real.norm_eq_abs,log_abs] at h
  exact h

theorem price_two (a : Spectrum) (z : K) (r : Fin a.size → L)
    (hz : algebraMap K ℂ z = (pseudoDet a : ℂ))
    (φ : L →ₐ[K] ℂ) (hr : ∀ i, φ (r i) = (a.value i : ℂ)) :
    -log (pseudoDet a) ≤
      (finrank ℚ K : ℝ) * ∑ i, logHeight₁ (r i) / (finrank ℚ L : ℝ) := by
  let b (i : Fin a.size) : L := if a.value i = 0 then 1 else r i
  have e : ∏ i, b i = algebraMap K L z := by
    apply φ.injective
    change φ (∏ i, b i) = φ (algebraMap K L z)
    rw [φ.commutes,hz,pseudoDet,map_prod,Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : a.value i = 0 <;> simp [b,h,hr]
  have h := product_height z b e
  rw [hz,Complex.norm_real,Real.norm_eq_abs,log_abs] at h
  refine h.trans_eq (congrArg ((finrank ℚ K:ℝ) * ·) (Finset.sum_congr rfl ?_))
  intro i _
  have ht : logHeight₁ (b i) = logHeight₁ (r i) := by
    unfold b
    split
    · rename_i hi
      have h0 : r i = 0 := φ.injective (by simp [hr,hi])
      simp [h0]
    · rfl
  rw [ht]

end BoundaryDomains.Bounds.LogPotential
