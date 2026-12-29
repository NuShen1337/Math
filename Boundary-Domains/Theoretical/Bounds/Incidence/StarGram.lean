import Theoretical.Bounds.Incidence.StarWeights
import Theoretical.Bounds.Box.BlockSum

/-! # The incidence column has a scalar Gram matrix over the original field -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

variable {S : Script I L K} {M : Meters I L s} {Z : Option I → Block ℂ d s}

theorem shape_field (hf : ∀ a l, Entries F (M a l)) (j : K) (i : Option I) :
    Entries F (shape S M j i) := by
  cases i with
  | none => exact Entries.zero F
  | some i =>
    by_cases h : S.root j = i
    · subst i;rw [shape_root];exact Entries.one F
    cases hb : S.branch j i with
    | none => rw [shape_blank (Ne.symm h) hb];exact Entries.zero F
    | some p =>
      obtain ⟨σ,a⟩ := p
      rw [shape_branch h hb]
      cases σ
      · exact hf _ _
      · exact (hf _ _).neg

theorem column_gram [Fintype I] (hz : Box F Z) (hm : ∀ a l, M a l ∈ unitary (Square s))
    (S : Script I L K) (j : K) :
    (pack Z (shape S M j))ᴴ * pack Z (shape S M j) =
      (lengthOf S j : ℂ) • (1 : Square s) := by
  rw [hz.product,Fintype.sum_option]
  simp only [shape_gram hm,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,
    ← Finset.sum_smul,show shape S M j none = 0 from rfl,conjTranspose_zero,zero_mul,
    zero_add,lengthOf,Nat.cast_add,Nat.cast_one,Nat.cast_sum,add_smul,one_smul]

end BoundaryDomains.Bounds.Panels
