import Theoretical.Bounds.BasisChange.FrameRotation
import Theoretical.Bounds.BasisChange.EdgeRotationMap
import Theoretical.Bounds.BasisChange.SpectralChange
import Theoretical.Bounds.BasisChange.RotationNorm

/-! # The inertia at fixed height is independent of all chosen orthonormal coordinates -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Module Inertia
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {r : V → ℕ} {E : V → V → Prop}
variable {d n m : ℕ} {p : ℝ} {U : Block ℂ d n} {W : Frames ℂ d r}
variable {R : Square n} {D : ∀ i, Square (r i)}

variable [Fintype V]

theorem inertia_rotation (hr : Rᴴ*R = 1) (hl : R*Rᴴ = 1)
    (hd : ∀ i, D i * (D i)ᴴ = 1) (E : V → V → Prop) (p : ℝ)
    (U : Block ℂ d n) (W : Frames ℂ d r) :
    inertia E (U*R) (r:=r) (fun i => W i * D i) p = inertia E U W p := by
  obtain ⟨e,he⟩ := target_rotation hd
  obtain ⟨k,hk⟩ := input_rotation hr
  apply Inertia.index_transport e k
  · intro x
    simp only [firstMap,LinearMap.comp_apply,he,hk,test_rotation,sandwich_rotation]
  · intro x
    simp only [secondMap,LinearMap.comp_apply,LinearMap.sub_apply,he,
      test_rotation,rotation_corner hl]

end BoundaryDomains.Bounds.Budget
