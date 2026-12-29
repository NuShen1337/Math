import Theoretical.Foundations.GameLoss.AnchorLoss
import Theoretical.Foundations.GameLoss.CrossVacancy
import Theoretical.Foundations.Saturation.PartitionMass

/-! # From an approximate table to one complete finite-dimensional strategy -/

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

theorem pair_loss (h : Fits F G.graph.Adj z L) (hr : Patched L N z) (hf : Filled N M K)
    (hd : 0 < d) (ht : 0 < G.weight x y) :
    G.lossAt M x y ≤ ((m+1:ℕ):ℝ) - score L + 16*(volume m n*z)^2 := by
  have hc : (∑ a, ∑ b, G.cost M x y a b) ≤ missing L + 16*(volume m n*z)^2*d := by
    by_cases hxy : x = y
    · subst y
      exact anchor_loss h hr hf ht
    · exact cross_loss h hr hf hxy ht
  rw [Arena.lossAt,score,div_le_iff₀ (by positivity : 0 < (d:ℝ))]
  refine hc.trans_eq ?_
  rw [missing,add_mul,sub_mul,div_mul_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)]

theorem table_strategy (h : Fits F G.graph.Adj z L) (hd : 0 < d) (hz : 0 ≤ z)
    (hs : 16*volume m n*z ≤ 1) :
    ∃ M : Strategy m n d, Measurement M ∧
      G.loss M ≤ ((m+1:ℕ):ℝ)-score L + 16*(volume m n*z)^2 := by
  obtain ⟨N,hr⟩ := repair_answers h hz hs
  obtain ⟨M,K,hf⟩ := fill_partial hr.row ⟨0,G.answers⟩
  exact ⟨M,hf.output,G.average_le fun _ _ ht => pair_loss h hr hf hd ht⟩

end BoundaryDomains.Saturation
