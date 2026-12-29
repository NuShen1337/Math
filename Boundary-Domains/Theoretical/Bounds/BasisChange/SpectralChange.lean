import Statement.Bounds.Inertia.InertiaData

/-! # Inertia under independent orthogonal changes of input and output coordinates -/

noncomputable section
namespace BoundaryDomains.Bounds.Inertia

open Module LinearMap
open scoped RealInnerProductSpace

variable {X Y Z : Type}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

theorem positive_transport (A B : Z →ₗ[ℝ] Z) (e : Z ≃ₗᵢ[ℝ] Z)
    (h : ∀ x, B (e x) = e (A x)) : positiveIndex B = positiveIndex A := by
  have hm : (positive A).map e.toLinearEquiv.toLinearMap = positive B := by
    unfold positive
    rw [Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨x,⟨a,ha,hx⟩,rfl⟩
      change ∃ a : ℝ, 0 < a ∧ B (e x) = a • e x
      exact ⟨a,ha,by rw [h,hx,map_smul]⟩
    · obtain ⟨x,rfl⟩ := e.surjective y
      rintro ⟨a,ha,hx⟩
      refine ⟨x,⟨a,ha,e.injective ?_⟩,rfl⟩
      rw [← h,hx,map_smul]
  unfold positiveIndex
  rw [← hm,e.toLinearEquiv.finrank_map_eq]

variable [FiniteDimensional ℝ Z]

theorem square_transport {A B : X →ₗ[ℝ] Z} (e : Z ≃ₗᵢ[ℝ] Z) (d : X ≃ₗᵢ[ℝ] X)
    (h : ∀ x, B x = e (A (d x))) (y : Z) :
    B (adjoint B (e y)) = e (A (adjoint A y)) := by
  have ht : d (adjoint B (e y)) = adjoint A y := by
    apply ext_inner_left ℝ
    intro x
    obtain ⟨u,rfl⟩ := d.surjective x
    rw [d.inner_map_map,adjoint_inner_right,adjoint_inner_right,h,e.inner_map_map]
  rw [h,ht]

theorem index_transport {T T' : X →ₗ[ℝ] Z} {U U' : Y →ₗ[ℝ] Z}
    (e : Z ≃ₗᵢ[ℝ] Z) (d : X ≃ₗᵢ[ℝ] X) (p : ℝ)
    (ht : ∀ x, T' x = e (T (d x))) (hu : ∀ x, U' x = e (U x)) :
    positiveIndex (difference T' U' p) = positiveIndex (difference T U p) := by
  apply positive_transport _ _ e
  intro x
  simp only [difference,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply]
  rw [square_transport e d ht,square_transport (A:=U) e (LinearIsometryEquiv.refl ℝ Y) hu,
    map_sub,map_smul]

end BoundaryDomains.Bounds.Inertia
