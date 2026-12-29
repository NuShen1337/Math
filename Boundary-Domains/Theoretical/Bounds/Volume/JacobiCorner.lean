import Theoretical.Bounds.Volume.ImageIdentity
import Theoretical.Bounds.Volume.GramDerivative
import Theoretical.Bounds.Volume.VolumeDerivative

/-! # One logarithmic derivative for every original column block, including rank zero -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

theorem corner_deriv (h₀ : ∀ i, IsProjection (P i)) (hq : IsPath P Q)
    (hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i)) (hy : Transport Q X Y)
    (i : V) (ht : 0 ≤ t) (hr : (Q t i).rank = (P i).rank)
    (hb : Bᴴ*B = 1) (he : B*Bᴴ = P i) :
    HasDerivAt (fun s => -volume ((Y s*B)ᴴ * (Y s*B)))
      (mass (Q t)*Q t i).trace.re t := by
  have hd := column_gram_deriv (hy.retreat t ht)
    (mass_star fun j => (hp t ht j).hermitian) B
  have hl := (log_det_deriv hd (gram_pos (hy.reciprocal t ht) hb)).neg
  rw [Matrix.mul_neg,trace_neg,Complex.neg_re,neg_neg,corner_trace,
    ← image_identity h₀ hq hp hy i ht hr hb he] at hl
  exact hl

theorem sum_deriv (h₀ : ∀ i, IsProjection (P i)) (hq : IsPath P Q)
    (hp : ∀ t ≥ 0, ∀ i, IsProjection (Q t i)) (hy : Transport Q X Y)
    (ht : 0 ≤ t) (hr : ∀ i, (Q t i).rank = (P i).rank) (hg : 0 < totalRank P)
    {W : Frames ℂ d r} (hw : Ortho W) (he : ∀ i, W i * (W i)ᴴ = P i) :
    HasDerivAt (fun s => ∑ i, -volume ((Y s*W i)ᴴ * (Y s*W i)))
      ((totalRank P:ℝ) * value P (Q t)) t := by
  have hh := HasDerivAt.fun_sum (u := univ)
    (A := fun i s => -volume ((Y s*W i)ᴴ*(Y s*W i)))
    (A' := fun i => (mass (Q t)*Q t i).trace.re)
    (fun i _ => corner_deriv h₀ hq hp hy i ht (hr i) (hw i) (he i))
  rw [← Complex.re_sum,← trace_sum,← Matrix.mul_sum] at hh
  rw [value,mul_div_cancel₀ _ (show (totalRank P:ℝ) ≠ 0 by positivity)]
  exact hh

end BoundaryDomains.Bounds.Flow
