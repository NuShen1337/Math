import Statement.Foundations.FiniteTest.FormulaTests
import Theoretical.Foundations.Oracle.RatRules

/-! # Computing the constructors of the feasibility language -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem run_coord : Run Zero Term.coord := by
  refine ⟨_,Run.iff_raw.mp (((Run.const 0).npair Run.id).succ),fun i => ?_⟩
  change parse (Nat.pair 0 i + 1) = Term.coord (read i)
  rw [parse,Nat.unpair_pair]
  simp

theorem run_const : Run Zero Term.const := by
  refine ⟨_,Run.iff_raw.mp (((Run.const 1).npair Run.id).succ),fun i => ?_⟩
  change parse (Nat.pair 1 i + 1) = Term.const (read i)
  rw [parse,Nat.unpair_pair]
  simp

theorem run_plus : Run Zero (fun p : Term × Term => p.1.plus p.2) := by
  refine ⟨_,Run.iff_raw.mp (((Run.const 2).npair Run.id).succ),fun i => ?_⟩
  change parse (Nat.pair 2 i + 1) = Term.plus (parse i.unpair.1) (parse i.unpair.2)
  rw [parse,Nat.unpair_pair]
  simp

theorem run_times : Run Zero (fun p : Term × Term => p.1.times p.2) := by
  refine ⟨_,Run.iff_raw.mp (((Run.const 3).npair Run.id).succ),fun i => ?_⟩
  change parse (Nat.pair 3 i + 1) = Term.times (parse i.unpair.1) (parse i.unpair.2)
  rw [parse,Nat.unpair_pair]
  simp

end BoundaryDomains.FiniteTest
