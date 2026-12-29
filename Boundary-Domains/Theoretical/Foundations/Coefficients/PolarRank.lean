import Theoretical.Foundations.Coefficients.Alignment
import Theoretical.Foundations.Coefficients.FieldSupport

/-! # Rank-controlled unitary completion on a standard space over the original field -/

noncomputable section
namespace BoundaryDomains.Alignment

open Matrix
open scoped Matrix ComplexOrder

variable {d : ℕ} {F : Coeff} {u v w : Fin d → ℂ} {b : ℂ}

theorem polar_rank {A : Square d} (h : ∀ i j, F.admits (A i j)) :
    ∃ U : unitary (Square d), (∀ i j, F.admits (U.val i j)) ∧
      (U.val-A).rank ≤ (Aᴴ*A-1).rank := by
  have hf (i j) : F.admits ((Aᴴ*A-1) i j) :=
    Coeff.sub (Coeff.product (A := Aᴴ) (fun i j => Coeff.conj (h j i)) h i j) (identity_field F _ _)
  have h1 : IsProjection (1 : Square d) := ⟨conjTranspose_one,Matrix.one_mul _⟩
  obtain ⟨P,_,hp,_,he,hr⟩ := field_trim h1 (identity_field F) hf
  rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at he
  have hg : Pᴴ*P = (A*P)ᴴ*(A*P) := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ,he]
  obtain ⟨U,hU,hu⟩ := align hp (Coeff.product h hp) hg
  refine ⟨U,hU,?_⟩
  have hs := RankCost.sylvester (U.val-A) P
  rw [Matrix.sub_mul,hu,sub_self,rank_zero] at hs
  rw [rank_one,Fintype.card_fin] at hr
  omega

end BoundaryDomains.Alignment
