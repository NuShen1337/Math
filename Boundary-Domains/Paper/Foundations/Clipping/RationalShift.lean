import Theoretical.Foundations.Clipping.Multiplicity
import Theoretical.Foundations.Clipping.UnionWindows
import Theoretical.Foundations.Clipping.IndependentValues
import Paper.Foundations.Correction.CorrectedValues

/-! # Producing any nonnegative rational offset without a saturation hypothesis -/

noncomputable section
namespace BoundaryDomains.Clip

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U : Type} {G : SimpleGraph V} {H : SimpleGraph W} {F : Coeff}
variable {k m n d s B : ℕ} {z t : ℝ}

theorem rational_offset (p b : ℕ) (hb : 0 < b) :
    ∃ (N : ℕ) (U : Type) (_ : Fintype U) (R : SimpleGraph U),
      ∀ F : Coeff, strict F R.Adj = N + (p:ℝ)/b ∧ soft F R.Adj = N + (p:ℝ)/b := by
  obtain ⟨C,L,_,hl,_⟩ := Correction.rational_correction hb
  let R := repeatGraph (repeatGraph L (b-1) ⊕g isolated 1) p
  have he : (p:ℝ) * (((b-1:ℕ):ℝ) * ((C:ℝ) - 1/b) + 1) =
      ((p*((b-1)*C):ℕ):ℝ) + (p:ℝ)/b := by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hb,Nat.cast_one]
    field_simp
    ring
  refine ⟨p*((b-1)*C),_,inferInstance,R,fun F => ?_⟩
  unfold R
  rw [strict_repeat,strict_add,strict_repeat,(isolated_endpoints _ _).1,(hl F).1,
    soft_repeat,soft_add,soft_repeat,(isolated_endpoints _ _).2,(hl F).2,Nat.cast_one]
  exact ⟨he,he⟩

theorem rational_shift (η : ℚ) (hη : 0 ≤ η) :
    ∃ (N : ℕ) (U : Type) (_ : Fintype U) (R : SimpleGraph U),
      ∀ F : Coeff, strict F R.Adj = N + (η:ℝ) ∧ soft F R.Adj = N + (η:ℝ) := by
  have he : (η:ℝ) = (η.num.toNat:ℝ) / η.den := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hη)).symm
  rw [he]
  exact rational_offset _ _ η.den_pos

end BoundaryDomains.Clip
