import Theoretical.Bounds.Observation.FixedLength
import Theoretical.Bounds.Volume.Reciprocal

/-! # Directional derivatives and the upper limit of the height integral -/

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

theorem log_curve (hy : Transport Q X Y) (hq : ∀ t ≥ 0, ∀ i, IsProjection (Q t i))
    (hT : 0 ≤ T) (i : Fin d) :
    ∃ (g : ℝ → ℝ) (C : ℝ → Square d), g 0 = 0 ∧
      g T = logList (metric_pos (hy.reciprocal T hT)) i ∧
      (∀ t ≥ 0, IsProjection (C t) ∧ (C t).rank = 1) ∧
      ∀ t ≥ 0, HasDerivAt g (pair (mass (Q t)) (C t)) t := by
  obtain ⟨Z,hz,he⟩ := fixed_length (metric_pos (hy.reciprocal T hT))
    (reciprocal_gram (hy.reciprocal T hT)) i
  choose! C hp hr hd using fun t (ht : 0 ≤ t) => direction_derivative hy ht (hq t ht) hz
  refine ⟨fun t => -volume ((Y t*Z)ᴴ*(Y t*Z)),C,?_,he,fun t ht => ⟨hp t ht,hr t ht⟩,hd⟩
  simp [volume,hy.startInv,hz]

theorem log_ceiling (hy : Transport Q X Y) (hq : ∀ t ≥ 0, ∀ i, IsProjection (Q t i))
    (hT : 0 ≤ T) (i : Fin d) :
    logList (metric_pos (hy.reciprocal T hT)) i ≤ (Fintype.card V:ℝ)*T := by
  obtain ⟨g,C,hz,he,hc,hd⟩ := log_curve hy hq hT i
  have h := sub_le_integral_of_hasDeriv_right_of_le (g:=g)
    (g':=fun t => pair (mass (Q t)) (C t)) (φ:=fun _ => (Fintype.card V:ℝ)) hT
    (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ht.1.le).hasDerivWithinAt)
    (continuous_const.integrableOn_Icc)
    (fun t ht => direction_upper (hq t ht.1.le) (hc t ht.1.le).1 (hc t ht.1.le).2)
  rwa [he,hz,sub_zero,integral_const,sub_zero,smul_eq_mul,mul_comm] at h

end BoundaryDomains.Bounds.Flow
