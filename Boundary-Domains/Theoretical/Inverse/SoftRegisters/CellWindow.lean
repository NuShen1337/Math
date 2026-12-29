import Theoretical.Inverse.SoftRegisters.SensorBlock

/-! # The same exact quadratic equation in a slot and in its ambient matrix -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

theorem error_place (i : Fin m) (h : errorPair t 1 X Y = 0) :
    errorPair t (slotProjection d i) (place i X) (place i Y) = 0 := by
  have he := congrArg (place i) h
  rw [errorPair,place_star,place_star,place_mul,place_mul,slotProjection]
  rw [place_zero,errorPair] at he
  simpa only [place,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one] using he

end BoundaryDomains.Payment
