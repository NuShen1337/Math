import Paper.Inverse.CoupledSquares.RepairAnswers
import Theoretical.Inverse.CoupledSquares.SquareCount

/-! # The context bound, with equality precisely when all ranks are full -/

noncomputable section
namespace BoundaryDomains.Coupled

open Matrix Finset Forms Reader Pauli
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V : Type} {d r n : ℕ} {A B C D P Q : Square d}
variable {s t : Bool} {δ z : ℝ}
variable {F : Coeff} {i j : Fin r} {q q' : Context r} {c e : Cell} {v : Label r}

variable {U : Table (Node r) d}

theorem sum_rows (U : Table (Node r) d) :
    totalRank U = ∑ q, totalRank (splitRows U q) :=
  Fintype.sum_prod_type (fun x => (U x).rank)

theorem rank_cap (h : Fits F (graph r).Adj z U) (hz : 0 ≤ z) (ht : 10*z < 1) :
    totalRank U ≤ quota r*d := by
  rw [sum_rows]
  have hs := sum_le_sum (s := univ) fun q _ => answer_cap (row_fits h q) hz ht
  rwa [sum_const,card_univ,smul_eq_mul,count_contexts] at hs

theorem order_cap (F : Coeff) (r : ℕ) (hd : 0 < d) (hz : 0 ≤ z) (ht : 10*z < 1) :
    optimum F (graph r).Adj d z ≤ quota r := by
  obtain ⟨U,hU,he⟩ := optimum_attained F (graph r).Adj d hz
  rw [← he,score,div_le_iff₀ (by positivity)]
  exact_mod_cast rank_cap hU hz ht

theorem full_rows (h : Fits F (graph r).Adj z U) (hd : 0 < d)
    (hz : 0 ≤ z) (ht : 10*z < 1) (he : (quota r:ℝ) ≤ score U) :
    ∀ q, totalRank (splitRows U q) = d := by
  rw [score,le_div_iff₀ (by positivity)] at he
  have hu : quota r*d ≤ totalRank U := by exact_mod_cast he
  intro q
  by_contra hf
  have hh := sum_lt_sum (s := univ) (fun p _ => answer_cap (row_fits h p) hz ht)
    ⟨q,mem_univ q,lt_of_le_of_ne (answer_cap (row_fits h q) hz ht) hf⟩
  rw [sum_const,card_univ,smul_eq_mul,count_contexts,← sum_rows] at hh
  exact hh.not_ge hu

theorem full_reading (h : Fits F (graph r).Adj z U) (hd : 0 < d)
    (hz : 0 ≤ z) (ht : 10*z < 1) (he : (quota r:ℝ) ≤ score U) :
    ∃ T : Family r d, (∀ q, Resolution 1 (T q)) ∧ Consistent T (656*z) := by
  choose T hT ht' using fun q => answer_resolution (row_fits h q) hz ht (full_rows h hd hz ht he q)
  exact ⟨T,hT,read_consistent h hz hT ht'⟩

end BoundaryDomains.Coupled
