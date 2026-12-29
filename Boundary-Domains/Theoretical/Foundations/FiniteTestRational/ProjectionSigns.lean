import Theoretical.Foundations.FiniteTestRational.ScaleIdempotent
import Theoretical.Foundations.FiniteTestRational.RationalCoordinates

/-! # Exact checking of the coefficient and projection clauses -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem integral_signs {b : ℕ} (real : Bool) (U : IntBlock d) (hb : 0 < b) :
    IntegralSigns real b U ↔
      IsProjection (unpack b U) ∧ ∀ i j, (subfield real).admits (unpack b U i j) := by
  rw [IntegralSigns,integer_hermitian U hb,integer_idem U hb]
  constructor
  · rintro ⟨hh,he,hf⟩
    refine ⟨⟨hh,he⟩,fun i j => ?_⟩
    cases real with
    | true => exact (rational_coordinate U hb i j).mp (hf rfl i j)
    | false => exact gaussian_coordinate b U i j
  · rintro ⟨h,hf⟩
    refine ⟨h.hermitian,h.idem,?_⟩
    rintro rfl i j
    exact (rational_coordinate U hb i j).mpr (hf i j)

end BoundaryDomains.FiniteTest
