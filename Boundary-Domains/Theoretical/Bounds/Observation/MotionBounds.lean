import Theoretical.Bounds.Observation.IntegrateLog
import Theoretical.Bounds.Observation.SpreadBounds

/-! # Integrating the one-column estimate without differentiating a spectral basis -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

open intervalIntegral

theorem log_motion (hq : IsPath P Q) (hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i))
    (hr : ∀ t ≥ 0, ∀ i, (Q t i).rank = (P i).rank)
    (hy : Transport Q X Y) (hg : 0 < totalRank P) (hd : 0 < d)
    (hT : 0 < T) (i : Fin d) (z : ℝ) :
    2*z*(logList (metric_pos (hy.reciprocal T hT.le)) i-T*score P) ≤
      T*((totalRank P:ℝ)*(average P Q T-score P)+z^2) := by
  obtain ⟨g,C,hz,he,hc,hd'⟩ := log_curve hy hp hT.le i
  let R := (totalRank P:ℝ)
  let b := z^2+(2*z-R)*score P
  have hct : ContinuousOn (fun t => value P (Q t)) (Set.Icc (0:ℝ) T) :=
    by
      have hm : ContinuousOn (fun t => mass (Q t)) (Set.Icc (0:ℝ) T) :=
        fun t ht => (mass_deriv (hq.2 t ht.1)).continuousAt.continuousWithinAt
      unfold value
      fun_prop
  have hint := (hct.integrableOn_Icc (μ:=MeasureTheory.volume)).const_mul R
  have h := sub_le_integral_of_hasDeriv_right_of_le (g:=fun t => 2*z*g t)
    (g':=fun t => 2*z*pair (mass (Q t)) (C t))
    (φ:=fun t => R*value P (Q t)+b) hT.le
    (fun t ht => ((hd' t ht.1).const_mul (2*z)).continuousAt.continuousWithinAt)
    (fun t ht => ((hd' t ht.1.le).const_mul (2*z)).hasDerivWithinAt)
    (hint.add continuous_const.integrableOn_Icc)
    (fun t ht => by
      have ha : totalRank (Q t) = totalRank P :=
        Finset.sum_congr rfl fun j _ => hr t ht.1.le j
      have hh := direction_square (hp t ht.1.le) ha hg hd (hc t ht.1.le).1 (hc t ht.1.le).2 z
      dsimp only [R,b]
      linarith only [hh])
  rw [hz,he,mul_zero,sub_zero,integral_add
    ((hct.intervalIntegrable_of_Icc hT.le).const_mul R) intervalIntegrable_const,
    integral_const_mul,integral_const,sub_zero,smul_eq_mul] at h
  have heq : (∫ t in (0:ℝ)..T, value P (Q t)) = T*average P Q T := by
    rw [average,← mul_assoc,mul_inv_cancel₀ hT.ne',one_mul]
  rw [heq] at h
  unfold b R at h
  linarith only [h]

end BoundaryDomains.Bounds.Flow
