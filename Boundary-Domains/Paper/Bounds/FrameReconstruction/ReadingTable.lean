import Theoretical.Bounds.FrameReconstruction.FrameRecoveryCast
import Paper.Bounds.FrameReconstruction.OracleRank
import Theoretical.Bounds.CertifiedFrames.RationalNearest
import Paper.Bounds.FrameRounding.CommonApproximation

/-! # The integer implementation and the analytic rounding theorem refer to the same matrix -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

open Matrix Factor Spectral
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

variable {d r j N : ℕ} {i : Fin d} {A : Grid d d} {B : Grid d r}
  {P : Square d} {C : Fin d → Fin d → Isolator.Data} {X : Block ℂ d r}

theorem computed_frame (hc : Input C P) (hp : IsProjection P)
    (hf : ∀ u v, RealAlg (P u v)) (hn : 0 < N) :
    let h := input_ready hc hp hf
    ∃ X : Block ℂ d P.rank, ∃ M : Grid d P.rank,
      Records M X ∧ (∀ u v, RealAlg (X u v)) ∧ Xᴴ*X = 1 ∧ X*Xᴴ = P ∧
      (∀ u v, ‖X u v - lift M N u v‖ ≤ 1/(4*(N:ℝ))) ∧
      (calculate C h N).map (Rat.castHom ℂ) =
        columnProjection (GridCost.integral (GridCost.rounded N (lift M N))) := by
  have hout (r : ℕ) (he : r = P.rank) (h : Ready r (oracle C)) :
      ∃ X : Block ℂ d P.rank, ∃ M : Grid d P.rank,
        Records M X ∧ (∀ u v, RealAlg (X u v)) ∧ Xᴴ*X = 1 ∧ X*Xᴴ = P ∧
        (∀ u v, ‖X u v - lift M N u v‖ ≤ 1/(4*(N:ℝ))) ∧
        (output (oracle C) h N).map (Rat.castHom ℂ) =
          columnProjection (GridCost.integral (GridCost.rounded N (lift M N))) := by
    subst r
    obtain ⟨X,hx,hy,hz,hw⟩ := from_input hc hp hf h
    refine ⟨X,frame (oracle C) h,hx,hy,hz,hw,mesh_error hx hn,?_⟩
    rw [output,reconstructed,integer_answer]
  exact hout _ (rank_read (oracle_records hc) hp) (input_ready hc hp hf)

end BoundaryDomains.Bounds.FrameCode
