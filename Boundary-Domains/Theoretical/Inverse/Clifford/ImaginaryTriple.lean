import Theoretical.Inverse.Clifford.PauliBase

/-! # The Gaussian rational skew triple of order two -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Polynomial Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Classical

variable {F : Coeff} {d k m n : ℕ} {A B C M N T U V : Square d}

theorem imaginary_three :
    (∀ i, Entries .gaussian (imaginaryTriple i) ∧ (imaginaryTriple i)ᴴ = -imaginaryTriple i ∧
      imaginaryTriple i * imaginaryTriple i = -1) ∧
    (∀ i j, i < j →
      imaginaryTriple i * imaginaryTriple j = -(imaginaryTriple j * imaginaryTriple i)) := by
  obtain ⟨hY,hZ,hX,hs,hz,hx⟩ := spin_rules
  obtain ⟨hu,hv,hw⟩ := spin_pairs
  obtain ⟨eY,eZ,eX⟩ := pauli_entries .gaussian
  have hi : Coeff.gaussian.admits Complex.I := ⟨0,1,by simp⟩
  constructor
  · intro i
    fin_cases i
    · exact ⟨eY,hY,hs⟩
    · refine ⟨eZ.smul hi,?_,?_⟩ <;>
        simp [imaginaryTriple,hZ,hz,smul_smul]
    · refine ⟨eX.smul hi,?_,?_⟩ <;>
        simp [imaginaryTriple,hX,hx,smul_smul]
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
    simp [imaginaryTriple,hu,hv,hw]

end BoundaryDomains.Factor
