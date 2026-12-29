import Theoretical.Inverse.EdgePhases.OffsetBounds

/-! # A periodic scalar and the phase needed to hit the quartic root -/

noncomputable section
namespace BoundaryDomains.Phase

open Matrix Reader Program RankCost Short Compiler RootTable
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

theorem aligned_scalar {M : ℕ} (hM : 0 < M) :
    ∃ (ξ : unitary ℂ) (β : ℝ), ξ^M = 1 ∧ |β| ≤ Real.pi/M ∧
      let c := rotation β * ξ.val
      c^4 - c^3 - c^2 - c + 1 = 0 := by
  obtain ⟨x,hx⟩ := circular_point
  obtain ⟨y,hy,hxy⟩ := angle_round x M hM
  refine ⟨⟨rotation y,circle_unit _⟩,x-y,?_,by rwa [abs_sub_comm],?_⟩
  · apply Subtype.ext
    simpa [rotation] using hy
  · have he : rotation (x-y) * rotation y = rotation x := by
      unfold rotation
      rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add,sub_add_cancel]
    dsimp only
    rw [he]
    exact hx

end BoundaryDomains.Phase
