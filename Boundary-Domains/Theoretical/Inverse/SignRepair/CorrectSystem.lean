import Theoretical.Inverse.SignRepair.CorrectOne

/-! # Repair at one generator leaves all earlier exact relations in place -/

noncomputable section
namespace BoundaryDomains.Pauli

open Matrix Finset Forms Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}

variable {σ : V → V → Bool} {X : Table V d}

theorem mean_near (ha : Symmetry 1 A) (hr : ‖residual s A B‖ ≤ δ)
    (hg : ‖mean s A B-C‖ ≤ (δ/2)^2) (ht : δ ≤ 1) : ‖B-C‖ ≤ δ := by
  have he : B - mean s A B = noise s A B := by
    rw [mean,noise]
    module
  have h := norm_sub_le_norm_sub_add_norm_sub B (mean s A B) C
  rw [he] at h
  have hz := (norm_nonneg _).trans hr
  nlinarith [noise_le ha hr]

theorem pivot [NeZero d] (hs : ∀ i j, σ i j = σ j i) (hd : ∀ i, σ i i = false)
    (h : Approx σ δ X) (ht : δ ≤ 1) (k : V) :
    ∃ Y : Table V d, Approx σ (δ+2*δ^2) Y ∧ FixedAt σ Y k ∧
      (∀ i, FixedAt σ X i → FixedAt σ Y i) ∧ ∀ i, ‖X i-Y i‖ ≤ δ := by
  choose Y hy using fun i =>
    correct_one (h.signs k) (h.signs i) (h.bound k i) ht
  have hk : Y k = X k := (hy k).2.2.1 (by simp [hd,phase_false])
  refine ⟨Y,⟨fun i => (hy i).1,?_⟩,?_,?_,?_⟩
  · intro i j
    exact corrected_bound (h.signs k) (h.signs i) (h.signs j) (hy i).1 (hy j).1
      (h.bound k i) (h.bound k j) (h.bound i j) (hy i).2.1 (hy j).2.1
  · intro j
    rw [hk]
    exact (hy j).2.2.2 _ _ (mean_sign (h.signs k) _ _)
  · intro i hi j
    have he : Y i = X i := (hy i).2.2.1 (by rw [hs k i];exact signed_reverse (hi k))
    rw [he]
    exact (hy j).2.2.2 _ _ (keep_sign (hi k) (hi j) _)
  · intro i
    exact mean_near (h.signs k) (h.bound k i) (hy i).2.1 ht

end BoundaryDomains.Pauli
