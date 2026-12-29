import Theoretical.Bounds.Weights.GramLower

/-! # The linear and quadratic errors in the Gram lower bound -/

noncomputable section
namespace BoundaryDomains.Bounds

open scoped Classical

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {m k r : ℕ} {ε b C D : ℝ}
  {T : Fin k → Finset (Fin k × Fin k)}

theorem small_block_energy {A : Block K r r} (h : ‖A‖ ≤ b) :
    energy A ≤ (r:ℝ)*b^2 := by
  have ht : energy A = pair 1 (Aᴴ*A) := by simp [energy,pair]
  rw [ht]
  refine (trace_le _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [l2_opNorm_conjTranspose_mul_self,← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem ClusterTests.matching_overlap (ht : ClusterTests T C D)
    (X : Fin k → Fin k → Block K m r) (hr : 0 < r) (he : 0 ≤ ε)
    (hx : ∀ i j, i ≠ j → (X i j)ᴴ * X i j = 1)
    (hin : ∀ i e, e ∈ T i → ‖(X i e.1)ᴴ * X i e.2 - 1‖ ≤ ε)
    (hout : ∀ i j, i ≠ j → ‖(X i j)ᴴ * X j i‖ ≤ b) :
    (k:ℝ)*r / (1 + (k-1:ℝ) * (24*C*D*ε + 3*b^2)) ≤ m := by
  rw [show 24*C*D*ε = 6*(C*D*(4*ε)) by ring]
  apply ht.lower (fun i j => X i j * (X i j)ᴴ) hr (by positivity) (sq_nonneg b)
  · exact fun i j h => frame_projection (hx i j h)
  · intro i e hem
    obtain ⟨ha,hb⟩ := ht.endpoints i e hem
    exact gram_error (hx _ _ ha) (hx _ _ hb) (hin i e hem)
  · intro i j h
    rw [frame_overlap (hx i j h)]
    exact small_block_energy (hout i j h)

end BoundaryDomains.Bounds
