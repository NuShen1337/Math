import Theoretical.Bounds.MarkedFrames.FrameChange
import Theoretical.Bounds.Weights.GramLower
import Theoretical.Foundations.Costs.SupportBasis

/-! # Recovering frames from projections over either scalar field -/

noncomputable section
namespace BoundaryDomains.Bounds

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V K : Type} [RCLike K] {s Δ d m n R : ℕ} {r : V → ℕ} {ε Φ : ℝ}

theorem range_frame_iff (P : Block K d d) (k : ℕ) :
    (IsProjection P ∧ P.rank = k) ↔
      ∃ U : Block K d k, Uᴴ * U = 1 ∧ U * Uᴴ = P := by
  constructor
  · rintro ⟨hp,rfl⟩
    exact hp.basis
  · rintro ⟨U,hu,rfl⟩
    exact frame_projection hu

theorem range_overlap {P Q : Block K d d} (hp : IsProjection P) (hq : IsProjection Q) :
    ∃ (X : Block K d P.rank) (Y : Block K d Q.rank),
      Xᴴ * X = 1 ∧ Yᴴ * Y = 1 ∧ X * Xᴴ = P ∧ Y * Yᴴ = Q ∧
      ‖P * Q‖ = ‖Xᴴ * Y‖ := by
  obtain ⟨X,hx,he⟩ := hp.basis
  obtain ⟨Y,hy,hf⟩ := hq.basis
  refine ⟨X,Y,hx,hy,he,hf,?_⟩
  exact (congrArg₂ (fun M N : Block K d d => ‖M * N‖) he hf).symm.trans
    (Anchor.frame_change hx hy)

end BoundaryDomains.Bounds
