import Theoretical.Inverse.BinaryContexts.ExactRows
import Theoretical.Foundations.Coefficients.EntryAlgebra

/-! # Splitting a complete row gives two sign marginals over the original field -/

noncomputable section
namespace BoundaryDomains.Binary

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {C V : Type} {d n b : ℕ} {F : Coeff} {z : ℝ}
variable {D : Questions C V} {T : Table D.Vertex d}

theorem margin_total {c : C} (hf : ∑ a, D.row T c a = 1) (i : Fin (D.width c)) :
    D.eventAt T c i false + D.eventAt T c i true = 1 := by
  rw [Questions.eventAt,Questions.eventAt,← sum_add_distrib,← hf]
  apply sum_congr rfl
  intro a _
  cases he : a.val i <;> simp

theorem margin_star (h : Fits F D.graph.Adj 0 T) {c : C} (i : Fin (D.width c)) (s : Bool) :
    (D.eventAt T c i s)ᴴ = D.eventAt T c i s := by
  rw [Questions.eventAt,conjTranspose_sum]
  refine sum_congr rfl fun a _ => ?_
  split
  · exact ((context_clique h c).proj a).hermitian
  exact conjTranspose_zero

theorem margin_entries (h : Fits F D.graph.Adj 0 T) {c : C}
    (i : Fin (D.width c)) (s : Bool) : Entries F (D.eventAt T c i s) := by
  apply Entries.sum
  intro a _
  split
  · exact (context_clique h c).coeff a
  exact Entries.zero _

theorem margin_on_answer (h : Fits F D.graph.Adj 0 T) {c : C}
    (i : Fin (D.width c)) (s : Bool) (a : D.Answers c) :
    D.eventAt T c i s * D.row T c a = if a.val i=s then D.row T c a else 0 := by
  rw [Questions.eventAt,Matrix.sum_mul,sum_eq_single_of_mem a (mem_univ _)]
  · split
    · exact ((context_orthogonal h c).proj a).idem
    exact Matrix.zero_mul _
  intro b _ hb
  split
  · exact (context_orthogonal h c).orth _ _ hb
  exact Matrix.zero_mul _

theorem margin_cross (h : Fits F D.graph.Adj 0 T) {c e : C}
    {i : Fin (D.width c)} {j : Fin (D.width e)} (hv : D.name c i = D.name e j)
    {s t : Bool} (hs : s ≠ t) :
    D.eventAt T c i s * D.eventAt T e j t = 0 := by
  rw [Questions.eventAt,Questions.eventAt,Matrix.sum_mul]
  refine sum_eq_zero fun a _ => ?_
  rw [Matrix.mul_sum]
  refine sum_eq_zero fun b _ => ?_
  split
  · rename_i ha
    split
    · rename_i hb
      apply norm_le_zero_iff.mp
      exact h.edge ⟨c,a⟩ ⟨e,b⟩ (Or.inr ⟨i,j,hv,by simpa [ha,hb] using hs⟩)
    exact Matrix.mul_zero _
  exact Matrix.zero_mul _

end BoundaryDomains.Binary
