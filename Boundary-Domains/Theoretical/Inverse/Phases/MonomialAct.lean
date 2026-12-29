import Theoretical.Inverse.Phases.FrameMaps

/-! # The unitary monomial action of linear changes of variables -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Finset RootTable
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {p m n k : ℕ} {K : Type} [Field K]

variable {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable (χ : Kˣ →* unitary ℂ)

theorem planes_scalar (g : E ≃ₗ[K] E) (w : Kˣ) (h : ∀ v, g v = w.val • v)
    (k : ℕ) : onPlanes k χ g = (χ (w^k)).val • (1 : Matrix (Plane K E k) (Plane K E k) ℂ) := by
  ext i j
  simp [onPlanes,moved_fixed g w h,phaseEntry,transport_scalar g w h,Matrix.one_apply]

theorem planes_one : onPlanes k χ (1 : E ≃ₗ[K] E) = 1 := by
  ext i j
  simp [onPlanes,moved_one,phaseEntry,transport_one,Matrix.one_apply]

variable [Fintype (Plane K E k)]

theorem planes_mul (g h : E ≃ₗ[K] E) :
    onPlanes k χ (g*h) = onPlanes k χ g * onPlanes k χ h := by
  ext i j
  simp [Matrix.mul_apply,onPlanes,mul_ite,moved_mul,phaseEntry,transport_mul]

theorem planes_unitary (g : E ≃ₗ[K] E) :
    onPlanes k χ g ∈ unitary (Matrix (Plane K E k) (Plane K E k) ℂ) := by
  have he : (onPlanes k χ g)ᴴ * onPlanes k χ g = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      have hu : star (phaseEntry χ g i).val * (phaseEntry χ g i).val = 1 :=
        (phaseEntry χ g i).property.1
      simp [Matrix.mul_apply,onPlanes,mul_ite]
      exact hu
    · have hn : moved g j ≠ moved g i := fun h => hij (moved_inj g h.symm)
      simp [Matrix.mul_apply,onPlanes,mul_ite,hn,hij]
  exact ⟨he,mul_eq_one_comm.mp he⟩

end BoundaryDomains.Phase
