import Theoretical.Foundations.GamePerfect.TransposedAnswers

/-! # The tracial loss is attained by a vector strategy -/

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

theorem maximal_loss (G : Arena m n) (hm : Measurement M) :
    G.vectorLoss M (fun i j => (M i j)ᵀ) 1 = G.loss M := by
  have hu : energy (1 : Square d) = d := by
    rw [projection_energy (show IsProjection (1 : Square d) from ⟨by simp,by simp⟩),rank_one,Fintype.card_fin]
  simp only [Arena.vectorLoss,hu,maximal_cost G hm,Arena.loss,Arena.lossAt,
    ← mul_div_assoc,← sum_div]

theorem Arena.sound_of_vectors (G : Arena m n)
    (hs : ∀ d, ∀ M N : Strategy m n d, Measurement M → Measurement N →
      ∀ T : Square d, T ≠ 0 → ε ≤ G.vectorLoss M N T) : G.sound ε := by
  intro d hd M hM
  have hI : (1:Square d) ≠ 0 := by
    intro h
    have hr := congrArg Matrix.rank h
    rw [rank_one,rank_zero,Fintype.card_fin] at hr
    omega
  rw [← maximal_loss G hM]
  exact hs _ _ _ hM hM.transposed _ hI

end BoundaryDomains.Saturation
