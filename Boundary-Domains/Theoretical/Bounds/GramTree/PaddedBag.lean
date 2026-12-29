import Statement.Bounds.GramTree.BagCompletion
import Theoretical.Foundations.Coefficients.FieldArithmetic

/-! # Extending a factor by zeros outside its bag -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

variable {ι : Type} {s : ℕ → Finset ι} {M : ℕ → Matrix ι ι ℂ} {I : Finset ι}

theorem pad_factor {G : Matrix ι ι ℂ} {Z : Matrix (Fin d) I ℂ}
    (hf : Entries F Z) (hm : Zᴴ*Z = principal I G) :
    ∃ B : Matrix (Fin d) ι ℂ, Entries F B ∧
      ∀ i ∈ I, ∀ j ∈ I, (Bᴴ*B) i j = G i j := by
  let B : Matrix (Fin d) ι ℂ := of fun a i => if hi : i ∈ I then Z a ⟨i,hi⟩ else 0
  refine ⟨B,fun a i => ?_,fun i hi j hj => ?_⟩
  · by_cases h : i ∈ I
    · simpa only [B,of_apply,dite_eq_left h] using hf a ⟨i,h⟩
    · simpa only [B,of_apply,dite_eq_right h] using F.zero
  have he := congrArg (fun A : Matrix I I ℂ => A ⟨i,hi⟩ ⟨j,hj⟩) hm
  simpa only [B,of_apply,dite_eq_left hi,dite_eq_left hj,principal,submatrix_apply,
    Matrix.mul_apply,conjTranspose_apply] using he

end BoundaryDomains.Bounds.Bag
