import Statement.Bounds.FrameReconstruction.ReadSamples
import Paper.Bounds.CertifiedFrames.AlgebraicRows
import Mathlib.Data.Rat.Floor

/-! # The projection trace determines the correct order from a single rational sample -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

open Matrix Factor Spectral
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

variable {d r j N : ℕ} {i : Fin d} {A : Grid d d} {B : Grid d r}
  {P : Square d} {C : Fin d → Fin d → Isolator.Data} {X : Block ℂ d r}

theorem rank_error (ha : Records A P) (hp : IsProjection P) :
    |((∑ i, A i i (4*d) : ℚ):ℝ) - P.rank| < 1/2 := by
  have ht : (∑ i, (P i i).re) = (P.rank:ℝ) := by
    simpa [Matrix.trace] using congrArg Complex.re hp.trace_eq_rank
  rw [← ht,Rat.cast_sum,← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
    (lt_of_le_of_lt (Finset.sum_le_sum fun i _ => (ha i i).2 (4*d)) ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,tolerance_cast,
    Nat.cast_mul,Nat.cast_ofNat,← mul_div_assoc,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem rank_read (ha : Records A P) (hp : IsProjection P) : readRank A = P.rank := by
  have h := abs_lt.mp (rank_error ha hp)
  have he : round (∑ i, A i i (4*d)) = (P.rank:ℤ) := by
    rw [← Rat.round_cast (α := ℝ),round_eq_iff,Set.mem_Ico,Int.cast_natCast]
    constructor <;> linarith
  rw [readRank,he,Int.toNat_natCast]

theorem input_ready (hc : Input C P) (hp : IsProjection P) (hf : ∀ u v, RealAlg (P u v)) :
    Ready (readRank (oracle C)) (oracle C) := by
  rw [rank_read (oracle_records hc) hp]
  exact ready hc hp hf

end BoundaryDomains.Bounds.FrameCode
