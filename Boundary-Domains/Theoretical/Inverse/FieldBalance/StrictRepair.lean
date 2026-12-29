import Theoretical.Inverse.FieldBalance.FieldCoordinates
import Theoretical.Inverse.Balance.Trim

/-! # Completing a strict clique at one chosen answer -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable [Fintype I] {T : Table I d}

theorem close_field_clique (h : Fits F (fun i j : I => i ≠ j) 0 T) (u : I) :
    ∃ Q : Table I d, Clique Q ∧ (∀ i, Entries F (Q i)) ∧
      (∑ i, Q i) = 1 ∧ ∀ i, Q i * T i = T i := by
  have hc : Clique T := ⟨h.proj,fun i j e => norm_le_zero_iff.mp (h.edge i j e)⟩
  let W := 1 - ∑ i, T i
  have hw : IsProjection W := (projection_one _).diff hc.projection (Matrix.one_mul _)
  have hf : Entries F W := (Entries.one F).sub (Entries.sum _ (fun i _ => h.coeff i))
  have he (i) : W * T i = 0 := by
    unfold W
    rw [Matrix.sub_mul,Matrix.one_mul,hc.left,sub_self]
  let Q (i) := (if i = u then W else 0) + T i
  refine ⟨Q,⟨?_,?_⟩,?_,?_,?_⟩
  · intro i
    unfold Q
    split
    · exact (combine_rank hw (hc.proj i) (he i)).1
    · rw [zero_add]; exact hc.proj i
  · intro i j hn
    unfold Q
    split <;> split
    · exact (hn (by subst i j; rfl)).elim
    · rw [zero_add,Matrix.add_mul,he,hc.orth i j hn,zero_add]
    · rw [zero_add,Matrix.mul_add,reverse_zero hw (hc.proj i) (he i),hc.orth i j hn,zero_add]
    · rw [zero_add,zero_add,hc.orth i j hn]
  · intro i
    unfold Q
    apply Entries.add _ (h.coeff i)
    split
    · exact hf
    · exact Entries.zero F
  · simp only [Q,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,W,sub_add_cancel]
  · intro i
    unfold Q
    split
    · rw [Matrix.add_mul,he,zero_add,(hc.proj i).idem]
    · rw [zero_add,(hc.proj i).idem]

end BoundaryDomains.Compiler
