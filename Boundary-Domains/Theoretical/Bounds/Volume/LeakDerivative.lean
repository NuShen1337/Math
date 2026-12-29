import Theoretical.Bounds.Volume.MetricBounds

/-! # The equation for the component outside the evolving range -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

theorem leak_eq (R J M : Square d) :
    -((-(1/2):ℝ) • (J*R + R*J - (2:ℝ) • (R*J*R))) * M +
      (1-R) * ((-(1/2):ℝ) • (J*M)) =
      (R - (1/2:ℝ) • (1 : Square d)) * J * ((1-R)*M) := by
  simp only [Matrix.neg_mul,Matrix.sub_mul,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_assoc]
  module

theorem leak_deriv (hq : IsPath P Q) (hy : Transport Q X Y) (i : V) (ht : 0 ≤ t) :
    HasDerivAt (fun s => (1-Q s i)*Y s*P i)
      ((Q t i - (1/2:ℝ) • (1 : Square d)) * mass (Q t) * ((1-Q t i)*Y t*P i)) t := by
  have he : HasDerivAt (fun s => 1-Q s i) (-velocity (Q t) i) t :=
    (hasDerivAt_pi.mp (hq.2 t ht) i).const_sub _
  have hd := (he.mul (hy.retreat t ht)).mul_const (P i)
  rw [velocity,leak_eq,Matrix.mul_assoc _ _ (P i)] at hd
  exact hd

theorem leak_bound {Q : Table V d} (hp : ∀ i, IsProjection (Q i)) (i : V) :
    ‖(Q i - (1/2:ℝ) • (1 : Square d)) * mass Q‖ ≤ 2*Fintype.card V := by
  apply (norm_mul_le _ _).trans
  refine mul_le_mul ?_ (mass_norm hp) (norm_nonneg _) (by norm_num)
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith [(hp i).norm_le_one,(projection_one d).norm_le_one]

end BoundaryDomains.Bounds.Flow
