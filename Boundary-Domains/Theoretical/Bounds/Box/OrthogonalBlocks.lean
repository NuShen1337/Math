import Statement.Bounds.Calibration.AlgebraData
import Theoretical.Bounds.Box.BlockSum
import Theoretical.Bounds.Panel.PortRepeat

/-! # Block coordinates of a partial unitary -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

theorem transport_map (ha : Aᴴ*A=1) (hb : Bᴴ*B=1) {M : Square s}
    (hm : M ∈ unitary (Square s)) : AxisMap (plane A) (plane B) (transport A B M) := by
  have h₁ : (B*M)ᴴ * (B*M) = 1 := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Mᴴ,hb,Matrix.mul_one]
    exact hm.1
  have h₂ : plane (B*M) = plane B := by
    rw [plane,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc B M,
      show M*Mᴴ=1 from hm.2,Matrix.mul_one,plane]
  exact h₂ ▸ plane_map ha h₁

theorem local_unit (ha : Aᴴ*A=1) (hb : Bᴴ*B=1) (h : AxisMap (plane A) (plane B) U) :
    localMap A B U ∈ unitary (Square s) := by
  have h₁ := h.left
  unfold plane at h₁
  change (localMap A B U)ᴴ * localMap A B U = 1 ∧ localMap A B U * (localMap A B U)ᴴ = 1
  have hQ := next_axis h ha rfl
  rw [localMap,Matrix.mul_assoc,conjTranspose_mul,conjTranspose_conjTranspose]
  constructor
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc B,← Matrix.mul_assoc (B*Bᴴ),h₁,hQ.1]
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc Bᴴ,show U*A*(U*A)ᴴ=plane B from hQ.2,plane,
      ← Matrix.mul_assoc,hb,Matrix.one_mul,hb]

theorem recover_map (h : AxisMap (plane A) (plane B) U) :
    transport A B (localMap A B U) = U := by
  have hl := h.left
  have hr := h.right
  unfold plane at hl hr
  rw [transport,localMap,← Matrix.mul_assoc B,← Matrix.mul_assoc B,hl,Matrix.mul_assoc,hr]

end BoundaryDomains.Bounds.Panels
