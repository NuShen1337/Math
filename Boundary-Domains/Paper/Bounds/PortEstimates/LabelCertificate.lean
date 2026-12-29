import Paper.Bounds.Weights.RowCopies

/-! # The weighted projection bound on the actual finite port set -/

noncomputable section
namespace BoundaryDomains.Bounds.Weighted

open scoped Classical

open Matrix Finset

variable {k r m : ℕ} {K : Type} [RCLike K] {B : Block ℝ k k} {d κ ξ C D : ℝ}
  {w : Fin k → Fin k → ℕ} {T : Fin k → Finset (CopyIndex k × CopyIndex k)}

theorem label_certificate (hk : 0 < k) (hr : 0 < r)
    (hb : B.PosSemidef) (hd : ∀ i, ∑ j, B i j = d) (hd' : 0 < d)
    (hw : ∀ i j, (w i j:ℝ) = B i j - (if i = j then B i i else 0))
    (hc : 0 ≤ C) (hD : 0 ≤ D) (hκ : 0 ≤ κ) (hξ : 0 ≤ ξ)
    (ha : ∀ i e, e ∈ T i → e.1 ∈ copies w i ∧ e.2 ∈ copies w i)
    (ht : ∀ i, Poincare (copies w i) (T i) C)
    (hsize : ∀ i, 2*((T i).card:ℝ) ≤ ((copies w i).card:ℝ)*D)
    (P : ↥(labels w) → Block K m m)
    (hp : ∀ x, IsProjection (P x) ∧ (P x).rank = r)
    (hi : ∀ x y : ↥(labels w), x.val.1 = y.val.1 → (x.val.2,y.val.2) ∈ T x.val.1 →
      energy (P x-P y) ≤ (r:ℝ)*κ)
    (he : ∀ x y : ↥(labels w), x.val.1 ≠ y.val.1 → mate x.val = y.val →
      pair (P x) (P y) ≤ (r:ℝ)*ξ) :
    (r:ℝ)*k*d/(B.trace + ((k:ℝ)*d - B.trace)*(6*(C*D*κ)+3*ξ)) ≤ m := by
  obtain ⟨hw₀,hws⟩ := symm_weights hb hw
  choose a ha' using row_nonempty w
  let f (i : Fin k) (b : CopyIndex k) : ↥(labels w) :=
    if h : b ∈ copies w i then ⟨⟨i,b⟩,in_labels h⟩
    else ⟨⟨i,a i⟩,mem_sigma.mpr ⟨mem_univ _,ha' i⟩⟩
  have hv (i b) (h : b ∈ copies w i) : (f i b).val = ⟨i,b⟩ := by simp [f,h]
  refine weighted_certificate hk hr hb hd hd' hw hc hD hκ hξ T ht hsize
    (fun i b => P (f i b)) (fun i b => hp _) ?_ ?_
  · intro i e h
    obtain ⟨h₁,h₂⟩ := ha i e h
    apply hi (f i e.1) (f i e.2)
    · rw [hv _ _ h₁,hv _ _ h₂]
    · rw [hv _ _ h₁,hv _ _ h₂]
      exact h
  · intro i j l h
    have hne : i ≠ j := by
      rintro rfl
      rw [hw₀] at h
      omega
    have h₁ : (⟨j,l⟩ : CopyIndex k) ∈ copies w i := by simp [copies,h]
    have h₂ : (⟨i,l⟩ : CopyIndex k) ∈ copies w j := by simp [copies,hws j i,h]
    apply he (f i ⟨j,l⟩) (f j ⟨i,l⟩)
    · rw [hv _ _ h₁,hv _ _ h₂]
      exact hne
    · rw [hv _ _ h₁,hv _ _ h₂]
      rfl

end BoundaryDomains.Bounds.Weighted
