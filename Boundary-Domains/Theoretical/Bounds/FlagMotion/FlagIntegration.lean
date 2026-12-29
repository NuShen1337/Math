import Theoretical.Bounds.FlagMotion.FlagSpeeds
import Theoretical.Bounds.FlagMotion.FlagEndpoint

/-! # Integrating the weighted sum of successive logarithmic volumes -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d m n : ℕ} {M N Z : Square d}
variable {V : Type} [Fintype V] {P : Table V d} {Q : ℝ → Table V d}
variable {X Y : ℝ → Square d} {t T : ℝ}

open intervalIntegral Forms

theorem joint_motion (hq : IsPath P Q) (hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i))
    (hr : ∀ t ≥ 0, ∀ i, (Q t i).rank = (P i).rank)
    (hy : Transport Q X Y) (hg : 0 < totalRank P) (hd : 0 < d)
    (hT : 0 < T) (z : Fin d → ℝ) :
    2*(∑ i, z i * (logList (metric_pos (hy.reciprocal T hT.le)) i-T*score P)) ≤
      T*((totalRank P:ℝ)*(average P Q T-score P) + ∑ i, (z i)^2) := by
  let h := metric_pos (hy.reciprocal T hT.le)
  let U : Frame d := h.isHermitian.eigenvectorUnitary
  let R := (totalRank P:ℝ)
  let b := (∑ i, (z i)^2)-R*score P
  have hct : ContinuousOn (fun t => value P (Q t)) (Set.Icc (0:ℝ) T) := by
    have hm : ContinuousOn (fun t => mass (Q t)) (Set.Icc (0:ℝ) T) :=
      fun t ht => (mass_deriv (hq.2 t ht.1)).continuousAt.continuousWithinAt
    unfold value
    fun_prop
  have hint := (hct.integrableOn_Icc (μ:=MeasureTheory.volume)).const_mul R
  have hd' t (ht : 0 ≤ t) := flag_derivative hy ht (hp t ht) (frame_cancel U) z (score P)
  have hi := sub_le_integral_of_hasDeriv_right_of_le
    (g:=fun t => 2*∑ i, z i * (flagGain (Y t) (U:Square d) i-t*score P))
    (g':=fun t => 2*∑ i, z i * (pair (mass (Q t)) (flagSlice (Y t) (U:Square d) i)-score P))
    (φ:=fun t => R*value P (Q t)+b) hT.le
    (fun t ht => (hd' t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hd' t ht.1.le).hasDerivWithinAt)
    (hint.add continuous_const.integrableOn_Icc)
    (fun t ht => by
      have ha : totalRank (Q t) = totalRank P :=
        Finset.sum_congr rfl fun j _ => hr t ht.1.le j
      have hh := flag_speed (frame_cancel U) (hy.reciprocal t ht.1.le) z
        (hp t ht.1.le) ha hg hd
      dsimp only [R,b]
      linarith only [hh])
  have hz (i : Fin d) : flagGain (Y 0) (U:Square d) i = 0 := by
    rw [hy.startInv,flagGain,prefix_zero (frame_cancel U),prefix_zero (frame_cancel U),sub_zero]
  have he (i : Fin d) : flagGain (Y T) (U:Square d) i = logList h i :=
    flag_endpoint h (reciprocal_gram (hy.reciprocal T hT.le)) i
  simp only [he,hz,zero_mul,sub_zero,mul_zero,sum_const_zero] at hi
  rw [integral_add ((hct.intervalIntegrable_of_Icc hT.le).const_mul R)
    intervalIntegrable_const,integral_const_mul,integral_const,sub_zero,smul_eq_mul] at hi
  have heq : (∫ t in (0:ℝ)..T, value P (Q t)) = T*average P Q T := by
    rw [average,← mul_assoc,mul_inv_cancel₀ hT.ne',one_mul]
  rw [heq] at hi
  exact hi.trans_eq (by dsimp [b,R]; ring)

end BoundaryDomains.Bounds.Flow
