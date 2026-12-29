import Statement.Inverse.GraphScore.BillData

/-! # From named projections to the sum of the clique ranks -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable (L : J → Row V) (P : Table (Node L) d)

theorem local_count (j : J) (a : ℕ)
    (h : ∀ b, totalRank (P ∘ entry L ⟨j,b⟩) +
      (if b = wbase (L j) then a else 0) = d) :
    (∑ b, totalRank (P ∘ entry L ⟨j,b⟩)) + a = Fintype.card (Bill (L j)) * d := by
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun b _ => h b)
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),
    Finset.sum_const,Finset.card_univ,smul_eq_mul] at hh
  exact hh

variable [Fintype J]

theorem occurrence_rank :
    totalRank (P ∘ occurrence L) = ∑ x, totalRank (P ∘ entry L x) := by
  unfold totalRank
  rw [Fintype.sum_prod_type]
  rfl

theorem occurrence_local (a : J → ℕ)
    (h : ∀ j b, totalRank (P ∘ entry L ⟨j,b⟩) +
      (if b = wbase (L j) then a j else 0) = d) :
    totalRank (P ∘ occurrence L) + ∑ j, a j = amount L * d := by
  rw [occurrence_rank,Fintype.sum_sigma,← Finset.sum_add_distrib]
  simp only [fun j => local_count L P j (a j) (h j),← Finset.sum_mul]
  unfold amount Stamp
  rw [Fintype.card_sigma]

theorem occurrence_full (h : ∀ b, totalRank (P ∘ (setup L).layout.label b) = d) :
    totalRank (P ∘ occurrence L) = amount L * d := by
  rw [occurrence_rank]
  have he (x : Stamp L) : totalRank (P ∘ entry L x) = d := h _
  simp only [he,Finset.sum_const,Finset.card_univ,smul_eq_mul,amount]

end BoundaryDomains.Compiler
