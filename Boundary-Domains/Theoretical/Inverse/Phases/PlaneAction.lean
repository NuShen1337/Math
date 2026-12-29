import Statement.Inverse.Phases.GrassData

/-! # The induced permutation and the scalar stabilizer -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

variable {E : Type} [AddCommGroup E] [Module K E]

theorem moved_one (L : Plane K E k) : moved 1 L = L := by
  apply Subtype.ext
  exact Submodule.map_id _

theorem moved_mul (g h : E ≃ₗ[K] E) (L : Plane K E k) :
    moved (g*h) L = moved g (moved h L) := by
  apply Subtype.ext
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨h v,⟨v,hv,rfl⟩,rfl⟩
  · rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v,hv,rfl⟩

theorem moved_inj (g : E ≃ₗ[K] E) : Function.Injective (moved (k := k) g) := by
  intro L M h
  have he := congrArg (moved g⁻¹) h
  simpa only [← moved_mul,inv_mul_cancel,moved_one] using he

theorem moved_fixed (g : E ≃ₗ[K] E) (w : Kˣ) (h : ∀ v, g v = w.val • v)
    (L : Plane K E k) : moved g L = L := by
  apply Subtype.ext
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v,hv,rfl⟩
    change g v ∈ L.val
    rw [h]
    exact L.val.smul_mem _ hv
  · intro v hv
    exact ⟨(w⁻¹).val • v,L.val.smul_mem _ hv,by
      change g _ = _
      rw [h,smul_smul,Units.mul_inv,one_smul]⟩

end BoundaryDomains.Phase
