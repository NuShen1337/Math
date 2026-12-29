import Theoretical.Foundations.FiniteTestSteps.CodedWindows
import Paper.Foundations.FiniteTestSteps.DenominatorScan

/-! # Unbounded search in either rational coefficient field -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem positive_equiv (real : Bool) (y : TestData) (hq : 0 < y.2.2.2.1) :
    (0 < y.2.2.2.1 ∧
      Reaches (subfield real) y.1.G.Adj ((y.2.2.1:ℝ)/y.2.2.2.1) y.2.2.2.2 y.2.1) ↔
        exactInput real (fromNumbers y) := by
  have h : 0 ≤ (y.2.2.1:ℚ)/y.2.2.2.1 := by positivity
  simp only [exactInput,fromNumbers,h,hq,true_and,Rat.cast_div,Rat.cast_natCast]
  rfl

theorem integer_enumeration (real : Bool) : Lists Zero (exactInput real) := by
  obtain ⟨f,hf,he⟩ := encode_window
  have hx : Run Zero (@id Query) := Run.id
  have hz := ((Run.const 0).qle hx.right.right.left).lists
  refine (hz.and ((list_numbers real).comp hf)).ext fun x => ?_
  constructor
  · rintro ⟨h,h'⟩
    have hu := (positive_equiv real (f x) (he x).1).mp h'
    rwa [(he x).2 h] at hu
  · intro h
    refine ⟨h.1,(positive_equiv real _ (he x).1).mpr ?_⟩
    rwa [(he x).2 h.1]

theorem enumerates_optimum (real : Bool) :
    Lists Zero (fun x : Query => 0 < x.2.1 ∧ 0 ≤ x.2.2.1 ∧
      (x.2.2.2:ℝ) ≤ optimum (subfield real) x.1.G.Adj x.2.1 x.2.2.1) := by
  refine (integer_enumeration real).ext fun x => ?_
  constructor
  · rintro ⟨hz,h⟩
    have hw : 0 ≤ (x.2.2.1:ℝ) := by exact_mod_cast hz
    exact ⟨h.1,hz,(BoundaryDomains.reaches_iff h.1 hw).mp h⟩
  · rintro ⟨hd,hz,h⟩
    have hw : 0 ≤ (x.2.2.1:ℝ) := by exact_mod_cast hz
    exact ⟨hz,(BoundaryDomains.reaches_iff hd hw).mpr h⟩

end BoundaryDomains.FiniteTest
