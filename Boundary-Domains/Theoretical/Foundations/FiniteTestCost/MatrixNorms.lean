import Statement.Foundations.FiniteTestCost.ArithmeticTrace

/-! # Scalar inequalities for recording intermediate coordinates -/

noncomputable section
namespace BoundaryDomains.FiniteVerify

open Matrix Effective Finset FiniteTest
variable {A B : Type}
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {r u v : ℝ} {M N : IntBlock d} {a b c : ℕ} {x y : GaussianInt}

theorem cast_size (b : ℕ) : ‖((b:GaussianInt):ℂ)‖ = b := by
  rw [map_natCast,Complex.norm_natCast]

theorem sign_size (x : ℤ) : ‖((x:GaussianInt):ℂ)‖ = |(x:ℝ)| := by
  rw [map_intCast]
  exact_mod_cast Complex.norm_intCast x

theorem two_mul_size (hu : ‖(x:ℂ)‖ ≤ u) (hv : ‖(y:ℂ)‖ ≤ v) :
    ‖((x*y:GaussianInt):ℂ)‖ ≤ u*v := by
  rw [map_mul,norm_mul]
  exact mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu)

theorem two_sub_size (hu : ‖(x:ℂ)‖ ≤ u) (hv : ‖(y:ℂ)‖ ≤ u) :
    ‖((x-y:GaussianInt):ℂ)‖ ≤ 2*u := by
  rw [map_sub,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hu hv)

theorem Small.raise (h : Small M u) (hv : u ≤ v) : Small M v :=
  fun i j => (h i j).trans hv

theorem small_identity (d : ℕ) : Small (1 : IntBlock d) 1 := by
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

theorem Small.adjoint (h : Small M u) : Small Mᴴ u := by
  intro i j
  rw [conjTranspose_apply,GaussianInt.toComplex_star,Complex.norm_conj]
  exact h j i

theorem Small.scaled (h : Small M u) (hx : ‖(x:ℂ)‖ ≤ v) : Small (x • M) (v*u) :=
  fun i j => two_mul_size hx (h i j)

theorem Small.sub (hm : Small M u) (hn : Small N u) : Small (M-N) (2*u) :=
  fun i j => two_sub_size (hm i j) (hn i j)

end BoundaryDomains.FiniteVerify
