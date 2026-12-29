import Paper.Inverse.FiniteTrace.TraceBounds
import Paper.Inverse.Limits.SupportMass

/-! # Two choices of the high singular subspace have the same trace -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V J I : Type} {w : Ultrafilter ℕ} {d k m n : ℕ}
  {A B C : SeqMat} {x y z : ℝ}

theorem inverse_cut (M : Square d) :
    ∃ L : Square d, ‖L‖ ≤ 1/2 ∧ IsProjection (L*M) ∧ (L*M).rank = badCount M 2 := by
  obtain ⟨L,hl,hp,hr⟩ := right_high M (show (0:ℝ)<2 by norm_num)
  exact ⟨L,by linarith,hp,hr⟩

theorem cut_lifts (A : SeqMat) :
    ∃ L P : SeqMat, (∀ n, ‖L.val n‖ ≤ 1/2) ∧
      (∀ n, IsProjection ((L*A).val n)) ∧ (∀ n, IsProjection (P.val n)) ∧
      (∀ n, ((L*A).val n).rank = (P.val n).rank) ∧
      ∀ n, ‖(A*(1-P)).val n‖ ≤ 2 := by
  choose L hl hu hr using fun n => inverse_cut (A.val n)
  choose P hp he hq using fun n => threshold_range (A.val n) (show (0:ℝ)≤2 by norm_num)
  exact ⟨⟨L,1/2,hl⟩,⟨P,1,fun n => (hp n).norm_le_one⟩,hl,hu,hp,
    fun n => (hr n).trans (he n).symm,hq⟩

theorem equal_rank_zero (w : Ultrafilter ℕ) (ha : ∀ n, IsProjection (A.val n))
    (hb : ∀ n, IsProjection (B.val n)) (he : ∀ n, (A.val n).rank = (B.val n).rank)
    (hz : quotient w A = 0) : quotient w B = 0 := by
  apply (quotient_zero _).mpr
  change Tendsto (fun n => hsSquare (B.val n)) (w : Filter ℕ) (𝓝 0)
  apply ((show Tendsto (fun n => hsSquare (A.val n)) (w : Filter ℕ) (𝓝 0) from
    (quotient_zero A).mp hz)).congr
  intro n
  rw [hs_projection (ha n),hs_projection (hb n),he n]

end BoundaryDomains.Tracial
