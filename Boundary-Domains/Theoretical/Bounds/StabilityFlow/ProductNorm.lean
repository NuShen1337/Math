import Theoretical.Bounds.Volume.MetricStep

/-! # Dependence of the mass and its products on the projection table -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

theorem product_change (a b c e : Square d) :
    ‖a*b-c*e‖ ≤ ‖a-c‖ * ‖b‖ + ‖c‖ * ‖b-e‖ := by
  rw [show a*b-c*e = (a-c)*b + c*(b-e) by
    rw [Matrix.sub_mul, Matrix.mul_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

variable {S : Table V d}

theorem mass_change (P S : Table V d) :
    ‖mass P - mass S‖ ≤ Fintype.card V * ‖P-S‖ := by
  rw [mass,mass,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  simpa using sum_le_sum (s := univ) (fun i _ => norm_le_pi_norm (P-S) i)

theorem left_change (hp : ∀ i, IsProjection (P i)) (hs : ∀ i, IsProjection (S i)) (i : V) :
    ‖mass P * P i - mass S * S i‖ ≤ 2 * Fintype.card V * ‖P-S‖ := by
  refine (product_change _ _ _ _).trans ((add_le_add
    (mul_le_mul (mass_change P S) (hp i).norm_le_one (norm_nonneg _) (by positivity))
    (mul_le_mul (mass_norm hs) (norm_le_pi_norm (P-S) i) (norm_nonneg _) (by positivity))).trans ?_)
  exact le_of_eq (by ring)

theorem right_change (hp : ∀ i, IsProjection (P i)) (hs : ∀ i, IsProjection (S i)) (i : V) :
    ‖P i * mass P - S i * mass S‖ ≤ 2 * Fintype.card V * ‖P-S‖ := by
  rw [← Matrix.l2_opNorm_conjTranspose,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
    (hp i).hermitian,(hs i).hermitian,mass_star (fun j => (hp j).hermitian),
    mass_star (fun j => (hs j).hermitian)]
  exact left_change hp hs i

theorem sandwich_change (hp : ∀ i, IsProjection (P i)) (hs : ∀ i, IsProjection (S i)) (i : V) :
    ‖P i * mass P * P i - S i * mass S * S i‖ ≤ 3 * Fintype.card V * ‖P-S‖ := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc]
  have hm := (norm_mul_le (mass P) (P i)).trans
    (mul_le_mul (mass_norm hp) (hp i).norm_le_one (norm_nonneg _) (by positivity))
  refine (product_change _ _ _ _).trans ((add_le_add
    (mul_le_mul (norm_le_pi_norm (P-S) i) hm (norm_nonneg _) (by positivity))
    (mul_le_mul (hs i).norm_le_one (left_change hp hs i) (norm_nonneg _) (by positivity))).trans ?_)
  exact le_of_eq (by ring)

end BoundaryDomains.Bounds.Flow
