import Statement.Bounds.SharedSharpness.CoordinatePole
import Paper.Bounds.LocalSmith.SmithChanges

/-! # Each simple coordinate pole contributes exactly one digit -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical Matrix
variable {d r p n : ℕ} {A : Block ℤ r d} {B : Block ℤ d r} {T : Block ℚ d d}

variable [Fact p.Prime]

theorem coordinate_length (p : ℕ) [Fact p.Prime] (i : Fin d) :
    length (coordinatePole p i) p = 1 := by
  let k : Fin d → Option ℤ := fun j => if j = i then some (-1) else none
  have h : (coordinatePole p i).map (Rat.castHom ℚ_[p]) = diagonal (localPower p ∘ k) := by
    rw [coordinatePole,map_diag]
    apply congrArg diagonal
    funext j
    by_cases e : j = i <;> simp [localPower,k,e]
  have he : (1 : Block ℤ_[p] d d).map PadicInt.Coe.ringHom = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  have hs := smith_changes (coordinatePole p i) (1 : (Block ℤ_[p] d d)ˣ) 1 k
    (by rw [Units.val_one,he,Matrix.one_mul,Matrix.mul_one,h])
  rw [hs.2.2,sum_eq_single i]
  · simp [k,depth]
  · intro j _ hj
    simp [k,hj,depth]
  simp

theorem coordinate_support (p : ℕ) (i k : Fin d) (h : i ≠ k) (u v j : Fin d) :
    coordinatePole p i u j = 0 ∨ coordinatePole p k v j = 0 := by
  by_cases hi : j = i
  · right
    subst j
    by_cases hv : v = i <;> simp [coordinatePole,hv,h]
  left
  by_cases hu : u = j <;> simp [coordinatePole,hu,hi]

end BoundaryDomains.Bounds.LocalIndex
