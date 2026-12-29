import Theoretical.Inverse.Clifford.PauliBase
import Theoretical.Inverse.Clifford.TensorSquare

/-! # Adding the fourth generator by doubling the order -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Polynomial Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ComplexConjugate Classical

variable {F : Coeff} {d k m n : ℕ} {A B C M N T U V : Square d}

variable {g : Fin 3 → Square d}

theorem oriented_rules (ha : Entries F A) (hs : Aᴴ = -A) (hh : A*A = -1) :
    Entries F (oriented A) ∧ (oriented A)ᴴ = -oriented A ∧
      oriented A * oriented A = -1 := by
  obtain ⟨_,hZ,_,_,hz,_⟩ := spin_rules
  refine ⟨tensor_entries ha (pauli_entries F).2.1,?_,?_⟩ <;>
    simp [oriented,tensor_star,hs,hZ,neg_tensor,tensor_mul,hh,hz,tensor_identity]

theorem fourth_rules (F : Coeff) (d : ℕ) :
    Entries F (fourth d) ∧ (fourth d)ᴴ = -fourth d ∧ fourth d * fourth d = -1 := by
  obtain ⟨hY,_,_,hs,_,_⟩ := spin_rules
  refine ⟨tensor_entries (Entries.one F) (pauli_entries F).1,?_,?_⟩ <;>
    simp [fourth,tensor_star,hY,tensor_neg,tensor_mul,hs,tensor_identity]

theorem oriented_pair (ha : A*B = -(B*A)) :
    oriented A * oriented B = -(oriented B * oriented A) := by
  simp only [oriented,tensor_mul,ha,neg_tensor]

theorem fourth_pair (A : Square d) : oriented A * fourth d = -(fourth d * oriented A) := by
  simp [oriented,fourth,tensor_mul,spin_pairs.1,tensor_neg]

theorem extend_rules (h : ∀ i, Entries F (g i) ∧ (g i)ᴴ = -g i ∧ g i * g i = -1)
    (he : ∀ i j, i < j → g i * g j = -(g j * g i)) :
    (∀ i, Entries F (extendTriple g i) ∧ (extendTriple g i)ᴴ = -extendTriple g i ∧
      extendTriple g i * extendTriple g i = -1) ∧
    (∀ i j, i < j → extendTriple g i * extendTriple g j =
      -(extendTriple g j * extendTriple g i)) := by
  have ho (i) := oriented_rules (h i).1 (h i).2.1 (h i).2.2
  constructor
  · intro i
    fin_cases i
    · exact ho 0
    · exact ho 1
    · exact ho 2
    · exact fourth_rules _ _
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
    simp [extendTriple,fourth_pair,oriented_pair (he 0 1 (by decide)),
      oriented_pair (he 0 2 (by decide)),oriented_pair (he 1 2 (by decide))]

end BoundaryDomains.Factor
