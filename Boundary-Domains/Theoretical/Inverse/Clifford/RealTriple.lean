import Theoretical.Inverse.Clifford.PauliBase
import Theoretical.Inverse.Clifford.TensorSquare

/-! # A real skew triple of order four -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Polynomial Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Classical

variable {F : Coeff} {d k m n : ℕ} {A B C M N T U V : Square d}

theorem real_three (F : Coeff) :
    (∀ i, Entries F (realTriple i) ∧ (realTriple i)ᴴ = -realTriple i ∧
      realTriple i * realTriple i = -1) ∧
    (∀ i j, i < j → realTriple i * realTriple j = -(realTriple j * realTriple i)) := by
  obtain ⟨hY,hZ,hX,hs,hz,hx⟩ := spin_rules
  obtain ⟨hu,hv,hw⟩ := spin_pairs
  obtain ⟨eY,eZ,eX⟩ := pauli_entries F
  constructor
  · intro i
    fin_cases i
    · refine ⟨tensor_entries eY (Entries.one F),?_,?_⟩
      · exact (tensor_star spin (1 : Square 2)).trans (by rw [hY,conjTranspose_one,neg_tensor]; rfl)
      · exact (tensor_mul spin spin (1 : Square 2) 1).trans (by
          rw [hs,one_mul,neg_tensor,tensor_identity])
    · refine ⟨tensor_entries eZ eY,?_,?_⟩
      · exact (tensor_star axis spin).trans (by rw [hZ,hY,tensor_neg]; rfl)
      · exact (tensor_mul axis axis spin spin).trans (by
          rw [hz,hs,tensor_neg,tensor_identity])
    · refine ⟨tensor_entries eX eY,?_,?_⟩
      · exact (tensor_star flip spin).trans (by rw [hX,hY,tensor_neg]; rfl)
      · exact (tensor_mul flip flip spin spin).trans (by
          rw [hx,hs,tensor_neg,tensor_identity])
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  · change tensor spin (1 : Square 2)*tensor axis spin = -(tensor axis spin*tensor spin (1 : Square 2))
    rw [tensor_mul,tensor_mul,hu,mul_one,one_mul,neg_tensor]
  · change tensor spin (1 : Square 2)*tensor flip spin = -(tensor flip spin*tensor spin (1 : Square 2))
    rw [tensor_mul,tensor_mul,hv,mul_one,one_mul,neg_tensor]
  · change tensor axis spin*tensor flip spin = -(tensor flip spin*tensor axis spin)
    rw [tensor_mul,tensor_mul,hw,neg_tensor]

end BoundaryDomains.Factor
