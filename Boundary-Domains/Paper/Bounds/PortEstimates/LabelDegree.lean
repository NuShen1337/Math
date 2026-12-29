import Paper.Bounds.PortEstimates.LabelCertificate
import Paper.Bounds.Sparse.OrdinaryEdges

/-! # Projection bounds from ordinary vertex degrees -/

noncomputable section
namespace BoundaryDomains.Bounds.Weighted

open scoped Classical

open Matrix Finset

variable {k r m : ℕ} {K : Type} [RCLike K] {B : Block ℝ k k} {d κ ξ C D : ℝ}
  {w : Fin k → Fin k → ℕ} {T : Fin k → Finset (CopyIndex k × CopyIndex k)}

/-- Only rows with at least two active ports need a Poincaré estimate.
Double counting uses no edge expansion. -/
theorem label_degree (hk : 0 < k) (hr : 0 < r)
    (hb : B.PosSemidef) (hd : ∀ i, ∑ j, B i j = d) (hd' : 0 < d)
    (hw : ∀ i j, (w i j:ℝ) = B i j - (if i = j then B i i else 0))
    (hc : 0 ≤ C) (hD : 0 ≤ D) (hκ : 0 ≤ κ) (hξ : 0 ≤ ξ)
    (ha : ∀ i e, e ∈ T i → e.1 ∈ copies w i ∧ e.2 ∈ copies w i)
    (hne : ∀ i e, e ∈ T i → e.1 ≠ e.2)
    (ht : ∀ i, 2 ≤ (copies w i).card → Poincare (copies w i) (T i) C)
    (hdeg : ∀ i, ∀ x ∈ copies w i,
      (((T i).filter fun e => e.1 = x ∨ e.2 = x).card : ℝ) ≤ D)
    (P : ↥(labels w) → Block K m m)
    (hp : ∀ x, IsProjection (P x) ∧ (P x).rank = r)
    (hi : ∀ x y : ↥(labels w), x.val.1 = y.val.1 → (x.val.2,y.val.2) ∈ T x.val.1 →
      energy (P x-P y) ≤ (r:ℝ)*κ)
    (he : ∀ x y : ↥(labels w), x.val.1 ≠ y.val.1 → mate x.val = y.val →
      RCLike.re (P x * P y).trace ≤ (r:ℝ)*ξ) :
    (r:ℝ)*k*d/(B.trace + ((k:ℝ)*d - B.trace)*(6*(C*D*κ)+3*ξ)) ≤ m := by
  refine label_certificate hk hr hb hd hd' hw hc hD hκ hξ ha ?_ ?_ P hp hi ?_
  · intro i
    rcases lt_or_ge (copies w i).card 2 with h | h
    · exact poincare_of_card_le_one (by omega) hc
    · exact ht i h
  · exact fun i => count_of_degree (ha i) (hne i) (hdeg i)
  · intro x y hxy hmate
    rw [pair, (hp x).1.hermitian]
    exact he x y hxy hmate

end BoundaryDomains.Bounds.Weighted
