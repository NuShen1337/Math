import Theoretical.Inverse.Neutral.ClockUnitary
import Theoretical.Inverse.Neutral.ClockEval

/-! # A block identity for the four residuals -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

theorem rotate_quad (X : Input d) :
    rotation X = quad (eval X (entryTerm false false)) (eval X (entryTerm false true))
      (eval X (entryTerm true false)) (eval X (entryTerm true true)) := by
  rw [rotation,quad_pair,quad_pair,turn,quad_product,quad_product]
  simp [entryTerm,eval,read_coin]

theorem total_comparison (X : Input d) (p q : ℕ) :
    tests X p q = rotation X * diagonalPair (reading p q (defect (X 0)) (defect (X 1)),
      reading p q (defect (X 0)) (defect (X 1))) * star (rotation X) -
      diagonalPair ((1 : Square d),nextReading p q (defect (X 0)) (defect (X 1))) := by
  rw [rotate_quad,quad_pair,quad_pair,quad_product,quad_star,quad_product,quad_sub]
  simp [tests,neutral,eval_difference,component,eval,read_following,read_current]

theorem comparison_value {X : Input d} (h : Feasible F X) (p q : ℕ) :
    blockError p q (defect (X 0)) (defect (X 1)) ⟨_,rotate_unitary h⟩ = tests X p q :=
  (total_comparison X p q).symm

theorem quad_inj {E G U V : Square d} (h : quad A B C D = quad E G U V) :
    A = E ∧ B = G ∧ C = U ∧ D = V := by
  have hh := (reindex finSumFinEquiv finSumFinEquiv).injective h
  exact ⟨Matrix.ext (fun i j => congrFun (congrFun hh (.inl i)) (.inl j)),
    Matrix.ext (fun i j => congrFun (congrFun hh (.inl i)) (.inr j)),
    Matrix.ext (fun i j => congrFun (congrFun hh (.inr i)) (.inl j)),
    Matrix.ext (fun i j => congrFun (congrFun hh (.inr i)) (.inr j))⟩

end BoundaryDomains.Clock
