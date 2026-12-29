import Theoretical.Inverse.MixedMoments.MomentExpansion
import Statement.Inverse.Transfer.ExpressionData

/-! # Expansion of the test under the standard scalar map -/

noncomputable section
namespace BoundaryDomains.Moment

open Finset Filter Topology
open scoped Classical ComplexOrder

open Program RankRing

variable {ι κ R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ} {t ε : ℚ}

theorem ring_rename (X : κ → R) (f : ι → κ) (h : Expr ι) :
    ringValue (algebraMap ℂ R) X (rename f h) = ringValue (algebraMap ℂ R) (X ∘ f) h := by
  induction h with
  | var => rfl
  | const => rfl
  | add _ _ a b => rw [rename,ringValue,a,b]; rfl
  | mul _ _ a b => rw [rename,ringValue,a,b]; rfl
  | adj _ a => rw [rename,ringValue,a]; rfl

theorem ring_sum (X : ι ⊕ Bool → R) (h : Expr ι) (N : ℕ) :
    ringValue (algebraMap ℂ R) X (orbitSum h N) =
      ∑ j ∈ range N, X (.inr false)^j * ringValue (algebraMap ℂ R) (X ∘ Sum.inl) h * (star (X (.inr false)))^j := by
  induction N with
  | zero => simp [orbitSum,ringValue]
  | succ n ih =>
    simp only [orbitSum,ringValue,ih,ring_rename,writer]
    exact shift_sum _ _ n

theorem ring_test (X : ι ⊕ Bool → R) (h : Expr ι) (N : ℕ) (t ε : ℚ) :
    ringValue (algebraMap ℂ R) X (test N t ε h) =
      residual N t ε (ringValue (algebraMap ℂ R) (X ∘ Sum.inl) h) (X (.inr false)) (X (.inr true)) := by
  simp only [test,ringValue,writer,ring_sum,residual,orbit,Rat.cast_inv,Rat.cast_natCast,
    Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat,Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc,one_mul,neg_smul,neg_mul,sub_eq_add_neg]

end BoundaryDomains.Moment
