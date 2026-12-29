import Theoretical.Bounds.Weights.CompleteParameters
import Theoretical.Bounds.Weights.GramLower

/-! # The complete-cluster moment bound as a specialization of the weighted one -/

noncomputable section
namespace BoundaryDomains.Bounds.Weighted

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {k r m : ℕ} {K : Type} [RCLike K] {C D κ ξ : ℝ}

theorem whole_moment (hk : 0 < k) (hr : 0 < r) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hκ : 0 ≤ κ) (hξ : 0 ≤ ξ) (T : Fin k → Finset (CopyIndex k × CopyIndex k))
    (ht : ∀ i, Poincare (copies allPorts i) (T i) C)
    (hs : ∀ i, 2*((T i).card:ℝ) ≤ ((k-1:ℕ):ℝ)*D)
    (P : Fin k → CopyIndex k → Block K m m)
    (hp : ∀ i a, IsProjection (P i a) ∧ (P i a).rank = r)
    (hi : ∀ i e, e ∈ T i → energy (P i e.1-P i e.2) ≤ (r:ℝ)*κ)
    (he : ∀ i j, i ≠ j → pair (P i ⟨j,0⟩) (P j ⟨i,0⟩) ≤ (r:ℝ)*ξ) :
    (k:ℝ)*r/(1+(k-1:ℝ)*(6*C*D*κ+3*ξ)) ≤ m := by
  obtain ⟨h₁,h₂,h₃⟩ := whole_parameters k
  have hx : 0 < (k:ℝ) := by positivity
  have hn := weighted_certificate hk hr (whole_gram k) h₁ hx h₃ hc hd hκ hξ T ht
    (fun i => by rw [(complete_copies i).2]; exact hs i) P hp hi (by
      intro i j l hl
      by_cases h : i=j
      · simp [allPorts,h] at hl
      · have h' : l=0 := by simpa [allPorts,h,Nat.lt_one_iff] using hl
        subst l
        exact he i j h)
  rw [h₂,show (r:ℝ)*k*k = k*((k:ℝ)*r) by ring,
    show (k:ℝ) + (k*k-k:ℝ)*(6*(C*D*κ)+3*ξ) =
      k*(1+(k-1:ℝ)*(6*C*D*κ+3*ξ)) by ring, mul_div_mul_left _ _ hx.ne'] at hn
  exact hn

end BoundaryDomains.Bounds.Weighted
