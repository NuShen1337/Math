import Theoretical.Inverse.Ancestors.AscendingBranch
import Theoretical.Inverse.Ancestors.SpectralBranches
import Paper.Inverse.Moving.AccumulatedAdvance

/-! # The two-adic obstruction at a prescribed physical order -/

noncomputable section
namespace BoundaryDomains.Clock.Curve

open Matrix Ordered Real Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable (L : Curve) {x y s r w t u v : ℝ} {d : ℕ} {R H A B P Q : Square d}

theorem valuation_obstruction (hd : 0 < d) (hR : 0 ≤ R) (hR' : R ≤ 1)
    (hH : 0 ≤ H) (hH' : H ≤ 1) (W : unitary (Square (d+d)))
    (h : ‖blockError L.p L.q R H W‖ ≤ t) :
    let k := d.factorization 2
    L.stepAt k/(10*((k:ℝ)+1)) ≤ t := by
  obtain ⟨a,ha,hu,hl,h₀⟩ := L.branches hd hR hR' hH hH' W h
  let k := d.factorization 2
  have ht := (norm_nonneg _).trans h
  have h₁ := L.upper_branch a ha hu ht (show d-1 < d by omega) (k+1)
  have h₂ := L.lower_branch a ha hl ht (show d/2 < d by omega) h₀ k
  have he : (d-1)/2^(k+1) = (d/2)/2^k := binary_meet hd
  rw [he,Nat.cast_succ,L.level_step] at h₁
  apply (div_le_iff₀ (by positivity)).mpr
  change L.stepAt k ≤ t*(10*((k:ℝ)+1))
  linarith only [h₁,h₂,L.accumulated_advance k]

end BoundaryDomains.Clock.Curve
