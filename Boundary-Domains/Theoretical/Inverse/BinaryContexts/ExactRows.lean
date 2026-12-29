import Theoretical.Inverse.BinaryContexts.ContextRank
import Theoretical.Foundations.Reader.CliqueRank

/-! # At the cap every answer list is an orthogonal partition -/

noncomputable section
namespace BoundaryDomains.Binary

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {C V : Type} {d n b : ℕ} {F : Coeff} {z : ℝ}
variable {D : Questions C V} {T : Table D.Vertex d}

theorem context_orthogonal (h : Fits F D.graph.Adj 0 T) (c : C) :
    Clique (D.row T c) := by
  have hr := context_clique h c
  exact ⟨hr.proj,fun i j he => norm_le_zero_iff.mp (hr.edge i j he)⟩

variable [Fintype C]

theorem context_full (h : Fits F D.graph.Adj 0 T) (hd : 0 < d) :
    score T = Fintype.card C ↔ ∀ c, ∑ a, D.row T c a = 1 := by
  rw [score,div_eq_iff (by positivity)]
  have hs : (totalRank T:ℝ) = Fintype.card C * (d:ℝ) ↔
      totalRank T = Fintype.card C * d := by norm_cast
  rw [hs,context_total]
  constructor
  · intro he c
    rw [← (context_orthogonal h c).full_iff]
    have hc (j : C) : totalRank (D.row T j) ≤ d :=
      context_rank h le_rfl j le_rfl (by simp)
    by_contra hn
    have hu : ∑ j, totalRank (D.row T j) < ∑ _ : C, d :=
      sum_lt_sum (fun i _ => hc _) ⟨c,mem_univ _,lt_of_le_of_ne (hc c) hn⟩
    rw [he,sum_const,card_univ,smul_eq_mul] at hu
    exact (lt_irrefl _ hu)
  intro he
  have hc (c : C) := (context_orthogonal h c).full_iff.mpr (he c)
  simp only [hc,sum_const,card_univ,smul_eq_mul]

end BoundaryDomains.Binary
