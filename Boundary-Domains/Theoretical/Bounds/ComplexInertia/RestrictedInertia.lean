import Statement.Bounds.Inertia.InertiaData

/-! # Adding zero directions to the target does not change the positive index -/

noncomputable section
namespace BoundaryDomains.Bounds.Inertia

open Module LinearMap
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {X Y Z : Type}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

variable {S : Submodule ℝ Z}

theorem supported_index {A : Z →ₗ[ℝ] Z} {B : S →ₗ[ℝ] S}
    (ha : ∀ x, A x ∈ S) (hb : ∀ x : S, (B x : Z) = A x) :
    positiveIndex B = positiveIndex A := by
  have he : (positive B).map S.subtype = positive A := by
    unfold positive
    rw [Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨x,⟨a,ha',hx⟩,rfl⟩
      exact ⟨a,ha',by rw [Submodule.subtype_apply,← hb,hx]; rfl⟩
    rintro ⟨a,ha',hz⟩
    have hv := S.smul_mem a⁻¹ (ha z)
    rw [hz,inv_smul_smul₀ ha'.ne'] at hv
    refine ⟨⟨z,hv⟩,⟨a,ha',Subtype.ext ?_⟩,rfl⟩
    rw [hb]
    exact hz
  have hi : Function.Injective (S.subtype.comp (positive B).subtype) :=
    fun _ _ h => Subtype.ext (Subtype.ext h)
  have hd := LinearMap.finrank_range_of_inj hi
  rw [LinearMap.range_comp,Submodule.range_subtype,he] at hd
  exact hd.symm

variable [FiniteDimensional ℝ Z]

theorem restricted_adjoint (T : X →ₗ[ℝ] Z) (ht : ∀ x, T x ∈ S) (w : S) :
    adjoint (T.codRestrict S ht) w = adjoint T w := by
  apply ext_inner_left ℝ
  intro x
  rw [adjoint_inner_right,adjoint_inner_right]
  rfl

end BoundaryDomains.Bounds.Inertia
