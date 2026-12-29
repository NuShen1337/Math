import Theoretical.Bounds.StabilityFlow.ProductNorm

/-! # A Lipschitz constant on projection tables in every dimension -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

open scoped NNReal

theorem velocity_change {S : Table V d}
    (hp : ∀ i, IsProjection (P i)) (hs : ∀ i, IsProjection (S i)) (i : V) :
    ‖velocity P i-velocity S i‖ ≤ 5 * Fintype.card V * ‖P-S‖ := by
  simp only [velocity,← smul_sub]
  rw [sub_sub_sub_comm,← smul_sub,
    show ∀ a b c e : Square d, a+b-(c+e) = (a-c)+(b-e) from fun a b c e => by abel]
  rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left (add_le_add ((norm_add_le _ _).trans
    (add_le_add (left_change hp hs i) (right_change hp hs i)))
    (mul_le_mul_of_nonneg_left (sandwich_change hp hs i) (by norm_num)))
    (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  exact le_of_eq (by ring)

theorem velocity_lipschitz (V : Type) [Fintype V] (d : ℕ) :
    LipschitzOnWith (5 * (Fintype.card V:ℝ≥0)) (velocity (V := V) (d := d))
      {P | ∀ i, IsProjection (P i)} := by
  refine LipschitzOnWith.of_dist_le_mul fun P hp S hs => ?_
  rw [dist_eq_norm,dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  simpa using velocity_change hp hs i

end BoundaryDomains.Bounds.Flow
