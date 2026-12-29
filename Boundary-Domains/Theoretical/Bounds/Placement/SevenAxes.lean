import Theoretical.Bounds.Placement.CongruentPair
import Theoretical.Bounds.Placement.FieldMask

/-! # A subfamily of coordinate axes and its scalar products -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels Program
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem restricted_coord {Z : Fin 7 → Block ℂ d s}
    (hz : ∀ i j, (Z i)ᴴ * Z j = if i = j then 1 else 0)
    (f : Fin 7 → Square s) (i : Fin 7) : (Z i)ᴴ * pack Z f = f i := by
  rw [pack,Matrix.mul_sum,sum_eq_single i]
  · rw [← Matrix.mul_assoc,hz,ite_eq_left rfl,Matrix.one_mul]
  · intro j _ hn
    rw [← Matrix.mul_assoc,hz,ite_eq_right (Ne.symm hn),Matrix.zero_mul]
  · simp

theorem restricted_gram {Z : Fin 7 → Block ℂ d s}
    (hz : ∀ i j, (Z i)ᴴ * Z j = if i = j then 1 else 0)
    (f : Fin 7 → Square s) : (pack Z f)ᴴ * pack Z f = ∑ i, (f i)ᴴ * f i := by
  calc
    _ = (∑ i, Z i * f i)ᴴ * pack Z f := rfl
    _ = _ := by
      rw [conjTranspose_sum,Matrix.sum_mul]
      exact sum_congr rfl fun i _ => by rw [conjTranspose_mul,Matrix.mul_assoc,restricted_coord hz]

theorem self_factor (h : IsProjection E) (x : ℚ) :
    ((x : ℂ) • E)ᴴ * ((x : ℂ) • E) = ((x^2 : ℚ) : ℂ) • E := by
  rw [conjTranspose_smul,h.hermitian,Matrix.smul_mul,Matrix.mul_smul,h.idem,smul_smul,
    star_ratCast,Rat.cast_pow,pow_two]

theorem scaled_gram (ha : Aᴴ * A = 1) (r : ℕ) :
    ((r : ℂ) • A)ᴴ * ((r : ℂ) • A) = ((r^2 : ℕ) : ℂ) • (1 : Square s) := by
  rw [conjTranspose_smul,star_natCast,Matrix.smul_mul,Matrix.mul_smul,ha,smul_smul,
    Nat.cast_pow,pow_two]

end BoundaryDomains.Bounds.Capacity
