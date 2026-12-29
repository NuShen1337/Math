import Theoretical.Foundations.FiniteTest.AllConstraint
import Theoretical.Foundations.FiniteTest.TraceSlack

/-! # A zero of the formula gives an admissible projection table -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {T : Graph} {x : Assignment} {real : Bool} {z t : ℚ}

theorem extract (hd : 0 < d) (hz : 0 ≤ z) (h : (formula real T d z t).evaluate x = 0) :
    Fits (field real) T.G.Adj z (decoded x T d) ∧ (t:ℝ) ≤ score (decoded x T d) := by
  obtain ⟨hv,hp,he⟩ := (check_formula real x T d z t).mp h
  refine ⟨⟨fun i => (hp i).1,fun i => (hp i).2,fun a b e => ?_⟩,
    margin_sufficient (fun i => (hp i).1) hd hv⟩
  exact (factor_norm _ (by exact_mod_cast hz : 0 ≤ (z:ℝ))).mpr ⟨_,he a b e⟩

end BoundaryDomains.FiniteTest
