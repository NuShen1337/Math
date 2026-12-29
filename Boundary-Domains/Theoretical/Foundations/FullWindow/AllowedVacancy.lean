import Theoretical.Foundations.FullWindow.AllowedScore
import Theoretical.Foundations.FullWindow.FullRows

/-! # The sum of the nonnegative row vacancies is m minus the score -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I : Type} {d m n b : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D P Q : Square d}

open Reader Bounds

variable {G : Arena m n} {L : Table (Node m n) d} {M N K : Strategy m n d}
variable {x y : Fin m} {a c : Fin n} {s : Fin m → Finset (Fin n)}

variable {U : Table G.vertices d}

theorem Arena.vacancy_formula (h : Fits F G.trimmed.Adj z U) (hd : 0 < d) (hz : 0 ≤ z)
    (hs : ∀ x, (G.allowed x).card ≤ b) (ht : ((b:ℝ)-1)*z < 1) (hb : 0 < b) :
    (∀ x, 0 ≤ 1-(totalRank (fun a => G.padZeros U (x,a)):ℝ)/d) ∧
      (∑ x, (1-(totalRank (fun a => G.padZeros U (x,a)):ℝ)/d)) = (m:ℝ)-score U := by
  obtain ⟨N,hr,_,_⟩ := repair_rows (Arena.pad_fits h hz) hz hb ht hs (Arena.removed_zero U)
  constructor
  · intro x
    rw [sub_nonneg,div_le_iff₀ (by positivity : 0 < (d:ℝ)),one_mul]
    have hc := hr.row_bound x
    rw [hr.sum_ranks] at hc
    exact_mod_cast hc
  · have hi : (∑ x, totalRank (fun a => G.padZeros U (x,a))) = totalRank U := by
      conv_rhs => rw [← Arena.pad_count U]
      simp only [totalRank,Fintype.sum_prod_type]
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,← sum_div,
      ← Nat.cast_sum,hi,score]

end BoundaryDomains.Saturation
