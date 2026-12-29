import Theoretical.Bounds.FrameAngles.AngleBounds
import Theoretical.Bounds.FrameAngles.ExactMesh

/-! # Three explicit error scales for the frame, least singular value and plane -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

open Matrix GridCost Capacity
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

variable {d r N : ℕ} {P Q : Square d} {A B : Block ℂ d r} {η : ℝ}

theorem frame_distances (hr : r ≤ d) (hη : 0 < η) (ht : η ≤ 1)
    (hn : 0 < N) (hs : 16*(d:ℝ) ≤ N*η) (hp : IsProjection P)
    (ha : Aᴴ*A = 1) (hv : A*Aᴴ = P) (hB : Entries .real B)
    (he : ∀ i j, ‖A i j-B i j‖ ≤ 1/(4*(N:ℝ))) :
    let W := integral (rounded N B)
    let R := (N:ℂ)⁻¹ • W
    let Q := columnProjection W
    ‖A-R‖ ≤ 3/(4*(N:ℝ))*Real.sqrt ((d:ℝ)*r) ∧
      3/(4*(N:ℝ))*Real.sqrt ((d:ℝ)*r) ≤ 3*η/64 ∧
      (∀ x : EuclideanSpace ℂ (Fin r), (1-η/16)*‖x‖ ≤ ‖toEuclideanLin R x‖) ∧
      ‖(1-Q)*P‖ ≤ η/16 ∧ ‖(1-P)*Q‖ ≤ (η/16)/(1-η/16) ∧
      ‖P-Q‖ ≤ (η/16)/(1-η/16) ∧ (η/16)/(1-η/16) ≤ η/8 := by
  have h₁ := rectangular_error hB hn he
  have h₂ := rectangular_scale hr hn hs
  have h₃ := h₁.trans (h₂.trans (by linarith : 3*η/64 ≤ η/16))
  have hu := integral_injective ha (h₃.trans (by linarith : η/16 ≤ 1/2))
  obtain ⟨hx,hy,hz⟩ := normalized_gaps ha hv hp hn h₃ (by linarith) hu
  refine ⟨h₁,h₂,stretch ha h₃,hx,hy,hz,?_⟩
  rw [div_le_iff₀ (by linarith : 0 < 1-η/16)]
  nlinarith [mul_nonneg hη.le (sub_nonneg.mpr ht)]

end BoundaryDomains.Bounds.FrameCode
