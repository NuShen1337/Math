import Statement.Bounds.Volume.MetricPath
import Theoretical.Bounds.Continuation.GlobalLinear
import Theoretical.Bounds.Flow.Spinning

/-! # Uniform bounds for the two metric equations -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open scoped NNReal

theorem directions_lip {J : Square d} {L : ℝ≥0} (hj : ‖J‖ ≤ L) :
    LipschitzWith L (directions J) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm,Prod.norm_def]
  simp only [directions,Prod.fst_sub,Prod.snd_sub,← smul_sub,← Matrix.sub_mul,← Matrix.mul_sub]
  apply max_le
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans ?_
    apply (norm_mul_le _ _).trans
    rw [mul_comm]
    exact mul_le_mul hj (norm_fst_le (x-y)) (norm_nonneg _) L.coe_nonneg
  rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans ?_
  exact (norm_mul_le _ _).trans (mul_le_mul hj (norm_snd_le (x-y))
    (norm_nonneg _) L.coe_nonneg)

theorem mass_norm [Fintype V] (hp : ∀ i, IsProjection (P i)) :
    ‖mass P‖ ≤ Fintype.card V := by
  apply (norm_sum_le _ _).trans
  simpa using sum_le_sum (s := univ) (fun i _ => (hp i).norm_le_one)

variable [Fintype V] {Q : ℝ → Table V d}

theorem mass_cont (hq : IsPath P Q) :
    Continuous (fun t : ℝ => mass (Q (max t 0))) := by
  have hh : ContinuousOn Q (Set.Ici 0) := fun t ht =>
    (hq.2 t ht).continuousAt.continuousWithinAt
  have hc : Continuous fun t : ℝ => Q (max t 0) :=
    hh.comp_continuous (continuous_id.max continuous_const) fun t => Set.mem_Ici.mpr (le_max_right t (0:ℝ))
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp hc

end BoundaryDomains.Bounds.Flow
