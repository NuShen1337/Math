import Theoretical.Bounds.CompleteSmith.LocalTransportUnit
import Theoretical.Bounds.CompleteSmith.LocalScales

/-! # Assembling simultaneous unit corrections including zero directions -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical Matrix
variable {d r p n : ℕ} {A : Block ℤ r d} {B : Block ℤ d r} {T : Block ℚ d d}

variable [Fact p.Prime]

theorem units_diagonal (u : Fin d → ℤ_[p]ˣ) :
    ∃ U : (Block ℤ_[p] d d)ˣ, U.val = diagonal (fun i => (u i).val) := by
  have h (v : Fin d → ℤ_[p]ˣ) :
      diagonal (fun i => (v i).val) * diagonal (fun i => ((v i)⁻¹).val) = 1 := by
    rw [diagonal_mul_diagonal]
    simp
  exact ⟨⟨_,_,h u,h (fun i => (u i)⁻¹)⟩,rfl⟩

theorem correct_pivots (X Y : (Block ℤ_[p] d d)ˣ) (a b : Fin d → ℚ_[p])
    (h : X.val.map PadicInt.Coe.ringHom * T.map (Rat.castHom ℚ_[p]) *
      Y.val.map PadicInt.Coe.ringHom = diagonal a)
    (hc : ∀ i, ∃ u : ℤ_[p]ˣ, (u.val : ℚ_[p]) * a i = b i) :
    ∃ U : (Block ℤ_[p] d d)ˣ,
      U.val.map PadicInt.Coe.ringHom * T.map (Rat.castHom ℚ_[p]) *
        Y.val.map PadicInt.Coe.ringHom = diagonal b := by
  choose u hu using hc
  obtain ⟨V,hv⟩ := units_diagonal u
  refine ⟨V*X,?_⟩
  rw [Matrix.mul_assoc] at h
  rw [Units.val_mul,Matrix.map_mul,Matrix.mul_assoc,Matrix.mul_assoc,h,
    hv,map_diag,diagonal_mul_diagonal]
  exact congrArg diagonal (funext hu)

end BoundaryDomains.Bounds.LocalIndex
