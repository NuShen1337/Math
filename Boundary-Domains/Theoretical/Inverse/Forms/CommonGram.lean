import Theoretical.Inverse.Forms.GramFrame
import Theoretical.Foundations.Coefficients.ColumnSupport

/-! # A multiplicity depending only on the coefficient field -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix Module
open scoped Matrix ComplexOrder

variable {d k m n r : ℕ} {F : Coeff} {A B X : Square d} {u v : Fin d → ℂ} {a : ℂ}

theorem repeat_rank (k : ℕ) (A : Block ℂ m n) :
    (repeatMap k A).rank = A.rank*k := by
  obtain ⟨P,D,hp,_,_,h₁,h₂,hr⟩ := range_matrix (F := .complex) (A := A) (fun _ _ => trivial)
  have he : (repeatMap k P).rank = A.rank*k := by rw [repeat_eq,amplify_rank k hp,hr]
  rw [← he]
  have h₁' := congrArg (repeatMap k) h₁
  have h₂' := congrArg (repeatMap k) h₂
  rw [repeat_mul] at h₁' h₂'
  exact le_antisymm ((congrArg Matrix.rank h₁'.symm).trans_le (rank_mul_le_left _ _))
    ((congrArg Matrix.rank h₂'.symm).trans_le (rank_mul_le_left _ _))

theorem common_amplification (F : Coeff) :
    ∃ k : ℕ, 0 < k ∧
      ∀ (d n : ℕ) (A : Block ℂ d n), (∀ i j, F.admits (A i j)) →
        ∃ (U : Block ℂ (d*k) (A.rank*k)) (X : Block ℂ (n*k) (A.rank*k)),
          (∀ i j, F.admits (U i j)) ∧ (∀ i j, F.admits (X i j)) ∧
          Uᴴ*U = 1 ∧ U*(Uᴴ*repeatMap k A) = repeatMap k A ∧ repeatMap k A * X = U := by
  refine ⟨copies F,copies_pos F,?_⟩
  intro d n A ha
  obtain ⟨P,D,hp,hf,hd,h₁,h₂,hr⟩ := range_matrix ha
  have h := amplified_basis hp hf
  dsimp only at h
  rw [hr] at h
  obtain ⟨U,hU,hu,hu'⟩ := h
  refine ⟨U,repeatMap (copies F) D * U,hU,Coeff.product (repeat_field _ hd) hU,hu,?_,?_⟩
  · rw [← Matrix.mul_assoc,hu',← repeat_eq,← repeat_mul,h₁]
  · rw [← Matrix.mul_assoc,← repeat_mul,h₂,repeat_eq,← hu',Matrix.mul_assoc,hu,Matrix.mul_one]

end BoundaryDomains.Factor
