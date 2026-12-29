import Paper.Inverse.CoupledSquares.ScoreRows
import Theoretical.Foundations.FiberWindow.CliqueSpan

/-! # The sharp four-answer clique bound before the stability argument -/

noncomputable section
namespace BoundaryDomains.Coupled

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {I : Type} [Fintype I] {d m b : ℕ} {F : Coeff} {z : ℝ} {r : ℕ}

theorem four_answer_cap {U : Table (Node r) d}
    (h : Fits F (graph r).Adj z U) (hz : 0 ≤ z) (ht : 3*z < 1) :
    totalRank U ≤ quota r*d := by
  have h₁ (q : Context r) : totalRank (splitRows U q) ≤ d := by
    have hp := row_fits h q
    have hc : Saturation.Controlled univ (splitRows U q) z :=
      ⟨fun i _ => hp.proj i,fun i _ j _ he => hp.edge i j he⟩
    have he : (((univ : Finset Answer).card:ℝ)-1)*z < 1 := by
      rw [card_univ,show Fintype.card Answer=4 by decide]
      norm_num
      linarith
    obtain ⟨Q,_,_,hr,_⟩ := Flips.clique_span hc (F:=F) (fun i _ => hp.coeff i) hz he
    rw [totalRank,← hr]
    exact (rank_le_card_height _).trans_eq (Fintype.card_fin _)
  rw [sum_rows]
  have hs := sum_le_sum (s:=univ) fun q _ => h₁ q
  rwa [sum_const,card_univ,smul_eq_mul,count_contexts] at hs

theorem four_answer_optimum (F : Coeff) (r : ℕ) (hd : 0 < d)
    (hz : 0 ≤ z) (ht : 3*z < 1) :
    optimum F (graph r).Adj d z ≤ quota r := by
  obtain ⟨U,hU,he⟩ := optimum_attained F (graph r).Adj d hz
  rw [← he,score,div_le_iff₀ (by positivity)]
  exact_mod_cast four_answer_cap hU hz ht

end BoundaryDomains.Coupled
