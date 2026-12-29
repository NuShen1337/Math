import Theoretical.Bounds.PrimitivePrice.LocalProduct
import Theoretical.Bounds.HeightExamples.RawHeight

/-! # Logarithmic contribution of a primitive leading coefficient -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Real NumberField Height Module Finset
open scoped NumberField Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
open Polynomial
variable {p : ℤ[X]} {ι : Type}

theorem norm_log_max (x : ℂ) : log (max ‖x‖ 1) = posLog ‖x‖ := by
  rw [posLog_def,Pi.sup_apply]
  rcases le_total ‖x‖ 1 with h|h
  · rw [max_eq_right h, log_one]
    exact (sup_eq_left.mpr (log_nonpos (norm_nonneg _) h)).symm
  · rw [max_eq_left h]
    exact (sup_eq_right.mpr (log_nonneg h)).symm

theorem embedding_height_formula [Fintype ι] {c : ℕ} (f : ι → K →+* L)
    (h : ∀ ψ : L →+* ℂ, Function.Bijective (fun i => ψ.comp (f i))) (x : K)
    (hc : 0 < c) (hp : p.IsPrimitive)
    (he : p.map (Int.castRingHom L) = C (c:L) * ∏ i, (X - C (f i x))) :
    (Fintype.card ι:ℝ) * absLogHeight₁ x =
      log (c:ℝ) + ∑ φ : K →+* ℂ, posLog ‖φ x‖ := by
  have hl := congrArg log (place_product f h x hc hp he)
  have hpos (φ : K →+* ℂ) : 0 < max ‖φ x‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [log_prod (fun i _ => mulHeight₁_ne_zero _),log_pow,
    log_mul (Nat.cast_ne_zero.mpr hc.ne') (prod_ne_zero_iff.mpr (fun φ _ => (hpos φ).ne')),
    log_prod (fun φ _ => (hpos φ).ne')] at hl
  simp only [norm_log_max] at hl
  have heq (i : ι) : log (mulHeight₁ (f i x)) = absLogHeight₁ x * (finrank ℚ L:ℝ) := by
    rw [← absolute_embedding (f i),absolute_degree,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]
    rfl
  simp only [heq,sum_const,card_univ,nsmul_eq_mul] at hl
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne' : (finrank ℚ L:ℝ) ≠ 0)
  rw [← hl]
  ring

end BoundaryDomains.Bounds.LogPotential
