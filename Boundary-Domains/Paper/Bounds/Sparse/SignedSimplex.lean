import Theoretical.Bounds.Distances.SimplexWindow

/-! # Recovering a vector family from a bounded-aspect point configuration -/

noncomputable section
namespace BoundaryDomains.Bounds.Simplex

open Matrix Finset
open scoped Classical

variable {p d m n : ℕ} {γ Φ ε : ℝ} {V : Type} [Fintype V]

theorem signed_simplex (hΦ : 1 < Φ) (hγ : γ = min 1 (Φ^2-1))
    (hp : p = 1 + ⌈1/γ⌉₊) (u : V → Block ℝ d 1) (hu : ∀ a, pair (u a) (u a) = 1) :
    ∃ (n : ℕ) (X : V → Labels p → Block ℝ n 1),
      (∀ a i, energy (X a i) = 1/2 + γ/4) ∧
      (∀ a b i j, (a,i) ≠ (b,j) → 1 ≤ energy (X a i - X b j) ∧
        energy (X a i - X b j) ≤ min (Φ^2) 2) ∧
      (∀ a b, pair (bary (signedWeights p γ) (X a))
        (bary (signedWeights p γ) (X b)) = pair (u a) (u b)) ∧
      ∀ (m : ℕ) (Y : V → Labels p → Block ℝ m 1),
        let v := fun a => bary (signedWeights p γ) (Y a)
        (∀ a, SameDistances (X a) (X a) (Y a) (Y a) → pair (v a) (v a) = 1) ∧
        (∀ a b, SameDistances (X a) (X b) (Y a) (Y b) → pair (v a) (v b) = pair (u a) (u b)) ∧
        (∀ a b (ε : ℝ), 0 ≤ ε → ε ≤ 1 → SoftDistances (X a) (X b) (Y a) (Y b) ε →
          |pair (v a) (v b) - pair (u a) (u b)| ≤ 12*ε/γ) := by
  have hg : 0 < γ := by rw [hγ]; exact lt_min zero_lt_one (by nlinarith)
  obtain ⟨h,hsize⟩ := simplex_size hg hp
  have hp' : 0 < p := by omega
  let e := Fintype.equivFin (Space d p V)
  have he := recovered hp' hg e u
  refine ⟨_,encode e γ u,radius h hg.le e u hu,?_,he,?_⟩
  · intro a b i j hn
    obtain ⟨hl,hu'⟩ := distance_window h hg hsize e u hu a b i j hn
    have hw : γ ≤ 1 ∧ γ ≤ Φ^2-1 := hγ ▸ ⟨min_le_left _ _,min_le_right _ _⟩
    exact ⟨hl,hu'.trans (le_min (by linarith) (by linarith))⟩
  · intro m Y
    refine ⟨fun a ha => (ha.read (signedWeights_zero p γ)).trans ((he a a).trans (hu a)),
      fun a b hab => (hab.read (signedWeights_zero p γ)).trans (he a b),?_⟩
    intro a b ε hε hε' hab
    have ht := signed_error hp' hg hε hε' hab
    rwa [he a b] at ht

end BoundaryDomains.Bounds.Simplex
