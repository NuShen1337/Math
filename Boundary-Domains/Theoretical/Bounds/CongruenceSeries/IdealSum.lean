import Theoretical.Bounds.CongruenceSeries.LocalMultiple

/-! # The diagonal contribution in the column tests -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem mod_identity_sum (p k : ℕ) :
    ModZero p k (∑ h : Fin k, ∑ l : Fin k, if h=l then (1 : Square s) else 0) := by
  have he : (∑ h : Fin k, ∑ l : Fin k, if h=l then (1 : Square s) else 0) =
      k • (1 : Square s) := by simp
  rw [he]
  intro i j
  by_cases hij : i=j
  · exact ⟨k,⟨1,local_one p,by simp⟩,by simp [hij]⟩
  · exact ⟨0,⟨0,local_zero p,by simp⟩,by simp [hij]⟩

theorem ModZero.square_minus (h : ModZero p k M) :
    ModZero p k ((M-1)ᴴ*(M-1)-1) := by
  rw [conjTranspose_sub, conjTranspose_one, sub_mul, one_mul, mul_sub, mul_one,
    show Mᴴ*M - Mᴴ - (M-1) - 1 = Mᴴ*M - Mᴴ - M by abel]
  exact ((h.star.mul h).sub h.star).sub h

end BoundaryDomains.Bounds.Capacity
