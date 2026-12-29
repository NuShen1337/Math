import Theoretical.Bounds.Volume.JacobiCorner
import Theoretical.Bounds.MetricCuts.LogSpectrum
import Theoretical.Bounds.Compression.Energy

/-! # One-dimensional logarithmic volume in a moving direction -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

variable {Z : Block ℂ d 1}

theorem direction_derivative (h : Transport Q X Y) (ht : 0 ≤ t)
    (hq : ∀ i, IsProjection (Q t i)) (hz : Zᴴ*Z = 1) :
    ∃ C : Square d, IsProjection C ∧ C.rank = 1 ∧
      HasDerivAt (fun s => -volume ((Y s*Z)ᴴ*(Y s*Z))) (pair (mass (Q t)) C) t := by
  have hm := mass_star fun i => (hq i).hermitian
  have hg := gram_pos (h.reciprocal t ht) hz
  have hu := isUnit_iff_ne_zero.mpr hg.det_pos.ne'
  have hd := (log_det_deriv (column_gram_deriv (h.retreat t ht) hm Z) hg).neg
  refine ⟨columnProjection (Y t*Z),columnProjection_proj _ hu,
    (columnProjection_rank _ hu).trans (Fintype.card_fin _),?_⟩
  rw [Matrix.mul_neg,trace_neg,Complex.neg_re,neg_neg,corner_trace] at hd
  rw [pair,hm]
  exact hd

theorem direction_upper (hq : ∀ i, IsProjection (P i))
    (hr : IsProjection R) (he : R.rank = 1) : pair (mass P) R ≤ Fintype.card V := by
  rw [pair_comm,mass,pair_sum]
  have h := Finset.sum_le_sum (s:=univ) fun i _ => overlap_le hr (hq i)
  simpa only [he,Nat.cast_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using h

end BoundaryDomains.Bounds.Flow
