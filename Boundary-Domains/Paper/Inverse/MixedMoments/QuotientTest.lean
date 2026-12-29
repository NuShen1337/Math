import Theoretical.Inverse.MixedMoments.MomentExpansion
import Paper.Inverse.TraceAlgebra.TraceProduct

/-! # The same rational expression in the quotient algebra -/

noncomputable section
namespace BoundaryDomains.Moment

open scoped Classical

open Program Tracial Filter Finset

variable {ι κ : Type*} {ω : Filter ℕ}

theorem poly_rename (X : κ → Product ω) (f : ι → κ) (h : Expr ι) :
    polynomial X (rename f h) = polynomial (X ∘ f) h := by
  induction h with
  | var => rfl
  | const => rfl
  | add _ _ a b => rw [rename,polynomial,a,b]; rfl
  | mul _ _ a b => rw [rename,polynomial,a,b]; rfl
  | adj _ a => rw [rename,polynomial,a]; rfl

theorem poly_sum (X : ι ⊕ Bool → Product ω) (h : Expr ι) (N : ℕ) :
    polynomial X (orbitSum h N) =
      ∑ j ∈ range N, X (.inr false)^j * polynomial (X ∘ Sum.inl) h * (star (X (.inr false)))^j := by
  induction N with
  | zero => simp [orbitSum,polynomial]
  | succ n ih =>
    simp only [orbitSum,polynomial,ih,poly_rename,writer]
    exact shift_sum _ _ n

theorem poly_test (X : ι ⊕ Bool → Product ω) (h : Expr ι) (N : ℕ) (t ε : ℚ) :
    polynomial X (test N t ε h) =
      residual N t ε (polynomial (X ∘ Sum.inl) h) (X (.inr false)) (X (.inr true)) := by
  simp only [test,polynomial,writer,poly_sum,residual,orbit,Rat.cast_inv,Rat.cast_natCast,
    Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat,Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc,one_mul,neg_smul,neg_mul,sub_eq_add_neg]

end BoundaryDomains.Moment
