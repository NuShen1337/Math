import Theoretical.Bounds.Volume.LogVolume
import Theoretical.Bounds.Volume.BlockProjection
import Theoretical.Bounds.Volume.MetricBounds

/-! # The ambient log volume grows at the total initial rank -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

theorem metric_deriv (h : HasDerivAt X ((1/2:ℝ) • (X t * J)) t) (hj : Jᴴ = J) :
    HasDerivAt (fun s => metric (X s)) (X t * J * (X t)ᴴ) t := by
  have hs : HasDerivAt (fun s => (X s)ᴴ) (((1/2:ℝ) • (X t * J))ᴴ) t := h.star
  have hd := h.mul hs
  rw [conjTranspose_smul,star_trivial,conjTranspose_mul,hj,Matrix.smul_mul,
    Matrix.mul_smul,← Matrix.mul_assoc,← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,
    one_smul] at hd
  exact hd

theorem metric_pos (he : M*N = 1) : (metric M).PosDef := by
  have hh : Nᴴ*Mᴴ = 1 := by rw [← conjTranspose_mul,he,conjTranspose_one]
  simpa only [metric,conjTranspose_conjTranspose] using left_inverse_gram hh

theorem ambient_trace (he : M*N = 1) (J : Square d) :
    ((metric M)⁻¹ * (M * J * Mᴴ)).trace = J.trace := by
  have hnm : N*M=1 := mul_eq_one_comm.mp he
  rw [reciprocal_gram he,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc Nᴴ N M,hnm,Matrix.mul_one,trace_mul_comm _ Mᴴ,
    ← Matrix.mul_assoc,← conjTranspose_mul,hnm,conjTranspose_one,Matrix.one_mul]

theorem trace_mass {Q : Table V d} (hp : ∀ i, IsProjection (Q i)) :
    (mass Q).trace.re = totalRank Q := by
  rw [mass,trace_sum,Complex.re_sum,totalRank,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [(hp i).trace_eq_rank,Complex.natCast_re]

theorem ambient_deriv (hy : Transport Q X Y) (ht : 0 ≤ t)
    (hp : ∀ i, IsProjection (Q t i)) (he : ∀ i, (Q t i).rank = (P i).rank) :
    HasDerivAt (fun s => volume (metric (X s))) (totalRank P : ℝ) t := by
  have hc := hy.reciprocal t ht
  have hh := metric_deriv (hy.advance t ht) (mass_star fun i => (hp i).hermitian)
  have hd := log_det_deriv hh (metric_pos hc)
  rw [ambient_trace hc,trace_mass hp,show totalRank (Q t) = totalRank P from
    sum_congr rfl fun i _ => he i] at hd
  exact hd

end BoundaryDomains.Bounds.Flow
