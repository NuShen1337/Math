import Theoretical.Inverse.ExactOrders.LowerIncrement
import Paper.Inverse.Moving.MovingComparison
import Theoretical.Inverse.Clocks.ClockSpectrum

/-! # Strict increase and both ordered comparisons on the same spectra -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y : ℝ} {d : ℕ} {R H : Square d}

theorem sorted_pairs (hR : 0 ≤ R) (hR' : R ≤ 1) (hH : 0 ≤ H) (hH' : H ≤ 1) :
    StrictMonoOn L.fast (Set.Icc 0 1) ∧
    (∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, |L.fast x-L.fast y| ≤ |x-y|) ∧
    0 ≤ nextReading L.p L.q R H ∧ nextReading L.p L.q R H ≤ reading L.p L.q R H ∧
    reading L.p L.q R H ≤ 1 ∧
    ∃ (hy : (reading L.p L.q R H).IsHermitian) (hf : (nextReading L.p L.q R H).IsHermitian),
      ∀ i : Fin d, let y := values hy i
                   let f := values hf i
                   (y - scale L.p L.q * y^L.γ ≤ f ∧ f ≤ y - L.b * y^L.γ) ∧
                   L.fast y ≤ f ∧ f ≤ L.slow y := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ordered_estimates L.hq L.hp.le hR hR' hH hH'
  obtain ⟨_,hl,h₅⟩ := L.moving_comparison
  have hy := (h₁.trans h₂).posSemidef.isHermitian
  have hf := h₁.posSemidef.isHermitian
  exact ⟨L.fast_increasing,hl,h₁,h₂,h₃,hy,hf,
    fun i => ⟨h₄ hy hf i,h₅ d R H hR hR' hH hH' hy hf i⟩⟩

end BoundaryDomains.Clock.Curve
