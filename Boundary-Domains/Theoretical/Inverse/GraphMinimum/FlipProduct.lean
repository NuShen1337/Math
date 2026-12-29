import Theoretical.Inverse.GraphMinimum.PairedCost
import Theoretical.Inverse.Estimates.GaugePolar

/-! # Invariance of the vertex cost under conjugation -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem half_transport {A : Square d} (ha : A ∈ unitary (Square d)) (U : Square d) :
    Residual.half (A*U*Aᴴ) = A*Residual.half U*Aᴴ := by
  have h : A*Aᴴ = 1 := (Unitary.mem_iff.mp ha).2
  rw [Residual.half,Residual.half,Matrix.mul_smul,Matrix.smul_mul,mul_sub,mul_one,sub_mul,h]

theorem count_transport {A : Square d} (ha : A ∈ unitary (Square d)) (U : Square d)
    (hz : 0 ≤ z) : badCount (A*U*Aᴴ) z = badCount U z := by
  have h : Aᴴ*A = 1 := (Unitary.mem_iff.mp ha).1
  have hl := Gauge.unitary_bound (d:=d) ⟨A,ha⟩
  have hr : ‖Aᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact hl
  apply le_antisymm (badCount_contract _ hl hr hz)
  have he := badCount_contract (A*U*Aᴴ) hr hl hz
  rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,h,one_mul,Matrix.mul_assoc,h,mul_one] at he

end BoundaryDomains.Minimum
