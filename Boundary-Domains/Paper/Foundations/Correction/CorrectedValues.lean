import Paper.Foundations.Correction.CorrectionBound
import Paper.Foundations.Correction.RationalExample

/-! # Volume I, Lemma 28.1. Rational subtraction at an exact physical order -/

noncomputable section
namespace BoundaryDomains.Correction

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k d n s : ℕ} {I : Type} {F : Coeff} {z : ℝ}

theorem corrected_values (F : Coeff) (hk : 4 ≤ k+1) (hn : 102848 ≤ n) :
    let H := graph k n
    let c := (cap k n:ℝ) - 4 / ((k:ℝ)+1)
    strict F H.Adj = c ∧ soft F H.Adj = c ∧
      ∃ T : Table (Occ k n) (k+1), Fits F H.Adj 0 T ∧ score T = c := by
  intro H c
  obtain ⟨T,ht,hs⟩ := order_witness F hk (by omega : 4 ≤ n)
  have h₁ : c ≤ strict F H.Adj := hs.ge.trans (ht.le_envelope (by omega))
  have h₂ := strict_le_soft F H.Adj
  have h₃ : soft F H.Adj ≤ c := corrected_soft F k hn
  exact ⟨le_antisymm (h₂.trans h₃) h₁,le_antisymm h₃ (h₁.trans h₂),T,ht,hs⟩

theorem rational_correction (hs : 1 ≤ s) :
    ∃ (C : ℕ) (L : SimpleGraph (Occ (4*s-1) 102848)), 0 < C ∧
      (∀ F : Coeff, strict F L.Adj = (C:ℝ)-1/s ∧ soft F L.Adj = (C:ℝ)-1/s) ∧
      ∃ T : Table (Occ (4*s-1) 102848) (4*s), Fits .rational L.Adj 0 T ∧
        score T = (C:ℝ)-1/s := by
  let k := 4*s-1
  have hk : k+1 = 4*s := by unfold k; omega
  have h : 4 ≤ k+1 := by omega
  have he : 4 / ((k:ℝ)+1) = 1 / (s:ℝ) := by
    have ht := congrArg (Nat.cast : ℕ → ℝ) hk
    push_cast at ht
    rw [ht]
    field_simp
  refine ⟨cap k 102848,graph k 102848,by unfold cap; positivity,fun F => ?_,?_⟩
  · obtain ⟨h₁,h₂,_⟩ := corrected_values F h (n := 102848) le_rfl
    rw [he] at h₁ h₂
    exact ⟨h₁,h₂⟩
  · have hw := (corrected_values .rational h (n := 102848) le_rfl).2.2
    rw [hk,he] at hw
    exact hw

end BoundaryDomains.Correction
