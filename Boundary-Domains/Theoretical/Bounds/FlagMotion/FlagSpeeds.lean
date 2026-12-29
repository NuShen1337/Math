import Theoretical.Bounds.FlagMotion.IncrementDirections

/-! # The joint instantaneous bound uses one Frobenius norm -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d m n : ℕ} {M N Z : Square d}
variable {V : Type} [Fintype V] {P : Table V d} {Q : ℝ → Table V d}
variable {X Y : ℝ → Square d} {t T : ℝ}

theorem flag_energy (hu : Zᴴ*Z = 1) (h : M*N = 1) (z : Fin d → ℝ) :
    energy (∑ i, z i • flagSlice N Z i) = ∑ i, (z i)^2 := by
  rw [energy,pair_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [pair_smul,pair_comm,pair_sum]
  simp [pair_smul,slice_pair hu h,pow_two]

theorem flag_pair (hu : Zᴴ*Z = 1) (h : M*N = 1) (z : Fin d → ℝ)
    (J : Square d) (s : ℝ) :
    pair (J+(-s) • (1 : Square d)) (∑ i, z i • flagSlice N Z i) =
      ∑ i, z i * (pair J (flagSlice N Z i)-s) := by
  rw [pair_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi : pair (flagSlice N Z i) 1 = 1 := by
    rw [pair,(slice_project hu h i).hermitian,Matrix.mul_one,
      (slice_project hu h i).trace_eq_rank,slice_rank hu h]
    simp
  rw [pair_smul,pair_comm,pair_add,pair_smul,hi,pair_comm _ J]
  ring

theorem flag_speed (hu : Zᴴ*Z = 1) (h : M*N = 1) (z : Fin d → ℝ)
    {A : Table V d} (hp : ∀ i, IsProjection (A i))
    (hr : totalRank A = totalRank P) (hg : 0 < totalRank P) (hd : 0 < d) :
    2*(∑ i, z i * (pair (mass A) (flagSlice N Z i)-score P)) ≤
      (totalRank P:ℝ)*(value P A-score P) + ∑ i, (z i)^2 := by
  have hn := energy_nonneg
    (mass A+(-score P) • (1 : Square d)+(-1:ℝ) • (∑ i, z i • flagSlice N Z i))
  rw [energy_expand,center_energy hp hr hg hd,flag_pair hu h,flag_energy hu h] at hn
  linarith

theorem prefix_derivative (hy : Transport Q X Y) (ht : 0 ≤ t)
    (hq : ∀ i, IsProjection (Q t i)) (hu : Zᴴ*Z = 1) (hn : n ≤ d) :
    HasDerivAt (fun s => prefixLog (Y s) Z hn)
      (pair (mass (Q t)) (prefixRange (Y t) Z hn)) t := by
  have hm := mass_star fun i => (hq i).hermitian
  have hg := gram_pos (hy.reciprocal t ht) (prefix_ortho hu hn)
  have hd := (log_det_deriv (column_gram_deriv (hy.retreat t ht) hm _) hg).neg
  rw [Matrix.mul_neg,trace_neg,Complex.neg_re,neg_neg,corner_trace] at hd
  rw [pair,hm]
  exact hd

theorem flag_derivative (hy : Transport Q X Y) (ht : 0 ≤ t)
    (hq : ∀ i, IsProjection (Q t i)) (hu : Zᴴ*Z = 1) (z : Fin d → ℝ) (s : ℝ) :
    HasDerivAt (fun u => 2*∑ i, z i * (flagGain (Y u) Z i-u*s))
      (2*∑ i, z i * (pair (mass (Q t)) (flagSlice (Y t) Z i)-s)) t := by
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.const_mul
  have hlin : HasDerivAt (fun u => u*s) s t := by simpa using (hasDerivAt_id' t).mul_const s
  rw [flagSlice,pair_sub]
  exact ((prefix_derivative hy ht hq hu i.isLt).sub
    (prefix_derivative hy ht hq hu i.isLt.le)).sub hlin

end BoundaryDomains.Bounds.Flow
