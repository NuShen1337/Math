import Statement.Inverse.ScalarExtension.FieldClifford
import Theoretical.Foundations.Coefficients.EntryAlgebra

/-! # The real two-dimensional building blocks -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Polynomial Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Classical

variable {F : Coeff} {d k m n : ℕ} {A B C M N T U V : Square d}

theorem pauli_entries (F : Coeff) :
    Entries F spin ∧ Entries F axis ∧ Entries F flip := by
  refine ⟨?_,?_,?_⟩ <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [spin,axis,flip,F.one,F.zero,Coeff.neg F.one]

theorem spin_rules :
    spinᴴ = -spin ∧ axisᴴ = axis ∧ flipᴴ = flip ∧
    spin*spin = -1 ∧ axis*axis = 1 ∧ flip*flip = 1 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [spin,axis,flip,Matrix.mul_apply,one_apply,Fin.sum_univ_two]

theorem spin_pairs :
    spin*axis = -(axis*spin) ∧ spin*flip = -(flip*spin) ∧
    axis*flip = -(flip*axis) := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [spin,axis,flip,Matrix.mul_apply,Fin.sum_univ_two]

end BoundaryDomains.Factor
