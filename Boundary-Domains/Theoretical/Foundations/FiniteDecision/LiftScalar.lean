import Theoretical.Foundations.FiniteDecision.SignalEval
import Theoretical.Foundations.FiniteDecision.SignalScalar

/-! # A scalar witness solves all matrix equations -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem lift_real_solution {q : J → Clause V} (h : Solvable q) (d : ℕ) :
    HasModel .complex (presentation q) d := by
  obtain ⟨x,hx,he⟩ := h
  have ht (i : Option V) : 1/2 ≤ extended x i ∧ extended x i ≤ 2 := by
    cases i
    · norm_num [extended]
    · exact hx _
  let X (i : Option V) := algebraMap ℂ (Square d) (phase (extended x i))
  have hs (i : Option V) :
      affine (X i) (star (X i)) = algebraMap ℝ (Square d) (extended x i) :=
    embed_signal (ht i)
  refine ⟨X,fun i => ⟨embed_unitary (phase_lift (ht i)).1,fun _ _ => trivial⟩,?_⟩
  simp_rw [← ring_eval]
  apply (read_all q X).mpr
  refine ⟨fun i j => Algebra.commutes _ _,?_,fun j => ?_⟩
  · rw [hs]
    exact map_one _
  · exact Clause.push (algebraMap ℝ (Square d)) (fun i => (hs (some i)).symm) (he j)

end BoundaryDomains.FiniteTest
