import Statement.Bounds.Spectra.LogData
import Mathlib.NumberTheory.Height.NumberField

/-! # Counting extensions of an embedding at the chosen archimedean place -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Filter Real Topology
open scoped Classical

variable {x y s t : ℝ}

open NumberField Height Module

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]

theorem embedding_height (z : K) :
    ∑ φ : K →+* ℂ, posLog ‖φ z‖ ≤ logHeight₁ z := by
  rw [NumberField.logHeight₁_eq,← Finset.sum_fiberwise Finset.univ InfinitePlace.mk
    (fun φ => posLog ‖φ z‖)]
  refine (le_of_eq ?_).trans (le_add_of_nonneg_right (finsum_nonneg fun _ => posLog_nonneg))
  apply Finset.sum_congr rfl
  intro v _
  have h (φ : K →+* ℂ) (hφ : φ ∈ Finset.univ.filter fun φ => InfinitePlace.mk φ = v) :
      posLog ‖φ z‖ = posLog (v z) := by
    rw [← (Finset.mem_filter.mp hφ).2, InfinitePlace.apply]
  rw [Finset.sum_congr rfl h,Finset.sum_const,InfinitePlace.card_filter_mk_eq,nsmul_eq_mul]

theorem base_height (z : K) (φ : K →+* ℂ) : -log ‖φ z‖ ≤ logHeight₁ z := by
  have h := Finset.single_le_sum (f := fun f : K →+* ℂ => posLog ‖f (z⁻¹)‖)
    (fun _ _ => posLog_nonneg) (Finset.mem_univ φ)
  have hx := h.trans (embedding_height _)
  rw [logHeight₁_inv,map_inv₀,norm_inv,posLog_def,Pi.sup_apply,log_inv] at hx
  exact (le_sup_right).trans hx

variable [Algebra K L] [FiniteDimensional K L] [Algebra K ℂ]

theorem extended_height (z : K) :
    (finrank K L:ℝ) * (-log ‖algebraMap K ℂ z‖) ≤ logHeight₁ (algebraMap K L z) := by
  let f (φ : L →+* ℂ) := posLog ‖φ ((algebraMap K L z)⁻¹)‖
  let i (φ : L →ₐ[K] ℂ) : L →+* ℂ := φ.toRingHom
  have hi : Function.Injective i := by
    intro φ ψ h
    exact AlgHom.ext fun x => DFunLike.congr_fun h x
  calc
    _ = ∑ _φ : L →ₐ[K] ℂ, -log ‖algebraMap K ℂ z‖ := by
      rw [Finset.sum_const,Finset.card_univ,AlgHom.card,nsmul_eq_mul]
    _ ≤ ∑ φ : L →ₐ[K] ℂ, f (i φ) := by
      refine Finset.sum_le_sum fun φ _ => ?_
      change -log ‖algebraMap K ℂ z‖ ≤ posLog ‖φ ((algebraMap K L z)⁻¹)‖
      rw [map_inv₀,φ.commutes,norm_inv,posLog_def,Pi.sup_apply,log_inv]
      exact le_sup_right
    _ = ∑ φ ∈ Finset.univ.image i, f φ := (Finset.sum_image hi.injOn).symm
    _ ≤ ∑ φ, f φ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => posLog_nonneg)
    _ ≤ _ := (embedding_height _).trans_eq (logHeight₁_inv _)

end BoundaryDomains.Bounds.LogPotential
