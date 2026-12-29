import Theoretical.Inverse.FreeFrame.Flatten
import Theoretical.Foundations.Coefficients.Alignment
import Theoretical.Foundations.Tables.Compactness
import Theoretical.Foundations.Tables.Edge
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! # Extending a stack with prescribed Gram matrix to a block isometry -/

noncomputable section
namespace BoundaryDomains.Column

open Matrix Program
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical MatrixOrder

variable {V : Type} {b d : ℕ} {Y : Table (Fin b) d} {P Q : Square d}

theorem full_stack (hb : 0 < b) (h : ∑ i, (Y i)ᴴ * Y i = Pᴴ * P) :
    ∃ Z : Table (Fin b) d, (∑ i, (Z i)ᴴ * Z i = 1) ∧ ∀ i, Z i * P = Y i := by
  let X := flat (inclusion (d := d) (⟨0,hb⟩ : Fin b))
  have hx : Xᴴ * X = 1 := inclusion_gram _
  have he : (X*P)ᴴ * (X*P) = (flat Y)ᴴ * flat Y := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Xᴴ,hx,Matrix.one_mul,flat_gram,h]
  obtain ⟨U,_,hu⟩ := Alignment.align (F := .complex) (fun _ _ => trivial) (fun _ _ => trivial) he
  refine ⟨blocks (U.val * X),?_,?_⟩
  · rw [← flat_gram,blocks_inverse,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc U.valᴴ,
      show U.valᴴ * U.val = 1 from U.property.1,Matrix.one_mul,hx]
  · have hp : (fun i => blocks (U.val*X) i * P) = Y := by
      have hf : flat (fun i => blocks (U.val*X) i * P) = flat Y := by
        rw [flat_right,blocks_inverse,Matrix.mul_assoc,hu]
      simpa only [flat_inverse] using congrArg (blocks (b := b) (d := d)) hf
    exact congrFun hp

theorem block_norm (h : ∑ i, (Y i)ᴴ * Y i = 1) (j : Fin b) : ‖Y j‖ ≤ 1 := by
  have hn (i) : 0 ≤ (Y i)ᴴ*Y i := (posSemidef_conjTranspose_mul_self _).nonneg
  have hi := Finset.single_le_sum (f := fun i => (Y i)ᴴ*Y i)
    (fun i _ => hn i) (Finset.mem_univ j)
  rw [h] at hi
  have he := CStarAlgebra.norm_le_norm_of_le_of_nonneg hi (hn j)
  rw [l2_opNorm_conjTranspose_mul_self] at he
  nlinarith [(projection_one d).norm_le_one]

end BoundaryDomains.Column
