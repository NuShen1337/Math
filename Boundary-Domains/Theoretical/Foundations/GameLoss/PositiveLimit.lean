import Theoretical.Foundations.GameLoss.SmallLoss

/-! # Closing the window without choosing a maximizing order -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

open Bounds

variable {N K : Strategy m n d}

theorem shrinking_cost (m n : ℕ) (he : 0 < ε) :
    ∃ z : ℝ, 0 < z ∧ 16*volume m n*z ≤ 1 ∧ 16*(volume m n*z)^2 < ε := by
  let r := min (1/16:ℝ) (ε/2)
  have h₀ : 0 < r := lt_min (by norm_num) (half_pos he)
  have h₁ : 16*r ≤ 1 := by
    have hb : r ≤ 1/16 := min_le_left _ _
    linarith
  have h₂ : r < ε := (min_le_right _ _).trans_lt (half_lt_self he)
  have hp := volume_pos m n
  refine ⟨r/volume m n,div_pos h₀ hp,?_,?_⟩
  · rwa [mul_assoc,mul_div_cancel₀ _ hp.ne']
  · rw [mul_div_cancel₀ _ hp.ne']
    nlinarith [mul_le_mul_of_nonneg_right h₁ h₀.le]

theorem Arena.limiting (ht : G.sound ε) :
    soft F G.graph.Adj ≤ ((m+1:ℕ):ℝ)-ε := by
  by_contra! hh
  obtain ⟨z,hz,hs,hc⟩ := shrinking_cost m n (sub_pos.mpr hh)
  have hl := (soft_le_envelope F G.graph.Adj hz).trans (Arena.window ht hz.le hs)
  linarith

end BoundaryDomains.Saturation
