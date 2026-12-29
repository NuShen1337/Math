import Theoretical.Bounds.Inertia.NonpositiveSide

/-! # Two dimension estimates for the inertia of a difference -/

noncomputable section
namespace BoundaryDomains.Bounds.Inertia

open Module LinearMap
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {X Y Z : Type}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
variable {p : ℝ} {T : X →ₗ[ℝ] Z} {U : Y →ₗ[ℝ] Z} {H : Z →ₗ[ℝ] Z}

theorem index_width (T : X →ₗ[ℝ] Z) (U : Y →ₗ[ℝ] Z) (p : ℝ) :
    positiveIndex (difference T U p) ≤ finrank ℝ Y + finrank ℝ X := by
  have he : positive (difference T U p) ≤ range U + range T := by
    apply Submodule.span_le.mpr
    rintro z ⟨a,ha,hz⟩
    have hz' : difference T U p z ∈ range U + range T := by
      apply Submodule.mem_sup.mpr
      exact ⟨_,⟨adjoint U z,rfl⟩,_,(range T).neg_mem
        ((range T).smul_mem ((1/p)^2) ⟨adjoint T z,rfl⟩),by simp [difference,sub_eq_add_neg]⟩
    rw [hz] at hz'
    exact (Submodule.smul_mem_iff _ ha.ne').mp hz'
  exact (Submodule.finrank_mono he).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add U.finrank_range_le T.finrank_range_le))

theorem index_zero (T : X →ₗ[ℝ] Z) (U : Y →ₗ[ℝ] Z) (p : ℝ) (hu : U = 0) :
    positiveIndex (difference T U p) = 0 := by
  have he : positive (difference T U p) = ⊥ := by
    apply eq_bot_iff.mpr
    apply Submodule.span_le.mpr
    rintro z ⟨a,ha,hz⟩
    change z = 0
    by_contra hn
    have ht := congrArg (fun v => inner ℝ v z) hz
    simp only [difference,hu,LinearMap.sub_apply,LinearMap.smul_apply,
      LinearMap.comp_apply,LinearMap.zero_apply,zero_sub,inner_neg_left,
      real_inner_smul_left] at ht
    rw [← adjoint_inner_right T,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at ht
    exact (show 0 < a*‖z‖^2 by positivity).not_ge (by rw [← ht]; exact neg_nonpos.mpr (by positivity))
  rw [positiveIndex,he,finrank_bot]

end BoundaryDomains.Bounds.Inertia
