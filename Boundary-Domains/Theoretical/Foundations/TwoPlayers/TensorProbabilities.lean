import Statement.Foundations.TwoPlayers.TensorStrategies
import Theoretical.Foundations.GamePerfect.TransposedAnswers
import Theoretical.Foundations.GamePerfect.TracialLoss

/-! # The tensor action and the complete outcome distribution -/

noncomputable section
namespace BoundaryDomains.Effective

open Matrix Finset Saturation Bounds
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m n : ℕ} {G : Arena m n} {M N : Strategy m n d} {P Q : Square d}

theorem tensorAction_eq (P Q T : Square d) : tensorAction P Q T = P * T * Qᵀ := by
  ext i j
  simp only [tensorAction,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem selfConsistent.matrix {T : Square d} (hc : selfConsistent M T) (x : Fin m) (a : Fin n) :
    M x a * T = T * (M x a)ᵀ := by
  simpa [tensorAction_eq] using hc x a

theorem tensor_energy (hp : IsProjection P) (hq : IsProjection Q) (T : Square d) :
    energy (P * T * Qᵀ) = pair T (P * T * Qᵀ) := by
  have h := transpose_projection hq
  unfold energy pair
  rw [conjTranspose_mul,conjTranspose_mul,h.hermitian,hp.hermitian]
  rw [Matrix.mul_assoc Qᵀ,trace_mul_comm,Matrix.mul_assoc _ _ Qᵀ,
    Matrix.mul_assoc _ Qᵀ Qᵀ,h.idem]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ P P,hp.idem]

theorem tensor_total (hm : Measurement M) (hn : Measurement N)
    (T : Square d) (x y : Fin m) :
    (∑ a, ∑ b, pair T (tensorAction (M x a) (N y b) T)) = energy T := by
  simp only [tensorAction_eq,← pair_sum,← Matrix.mul_sum,← Matrix.transpose_sum,hn.full,
    Matrix.transpose_one,Matrix.mul_one,← Matrix.sum_mul,hm.full,Matrix.one_mul,energy]

theorem tensor_budget (G : Arena m n) (hm : Measurement M) (hn : Measurement N)
    (T : Square d) :
    tensorSuccess G M N T + (∑ x, ∑ y, (G.weight x y:ℝ) *
      ∑ a, ∑ b, G.amplitude M N T x y a b) = energy T := by
  conv_rhs => rw [← one_mul (energy T),← G.total_weight]
  unfold tensorSuccess
  simp only [← sum_add_distrib,Finset.sum_mul,← mul_add]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => congrArg (_ * ·) ?_
  rw [← tensor_total hm hn T x y]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [Arena.amplitude,tensorAction_eq,tensor_energy ((hm.clique x).proj a)
    ((hn.clique y).proj b)]
  split <;> simp

theorem tensor_scale (G : Arena m n) (M N : Strategy m n d) (T : Square d) (r : ℝ) :
    tensorSuccess G M N (r • T) = r^2 * tensorSuccess G M N T := by
  have he (A : Square d) : pair (r • T) (r • A) = r^2 * pair T A := by
    rw [pair_smul,Bounds.pair_comm,pair_smul,Bounds.pair_comm,sq,mul_assoc]
  simp only [tensorSuccess,tensorAction_eq,Matrix.mul_smul,Matrix.smul_mul,he,
    Finset.mul_sum, mul_ite,mul_zero]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [mul_left_comm]

theorem energy_scale_real (T : Square d) (r : ℝ) :
    energy (r • T) = r^2 * energy T := by
  unfold energy
  rw [pair_smul,Bounds.pair_comm,pair_smul,sq,mul_assoc]

end BoundaryDomains.Effective
