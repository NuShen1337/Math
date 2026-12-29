import Statement.Foundations.OrbitResidual.OrbitCounts
import Theoretical.Foundations.Costs.CountRules
import Theoretical.Foundations.Tables.Edge

/-! # The identity is covered by the translated defect and the residual -/

noncomputable section
namespace BoundaryDomains.CyclicCost

open Matrix Finset Residual Correction
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {s d : ℕ} {z : ℝ}

theorem additive_bound {I : Type} (X : I → Square d) (S : Finset I)
    (hz : 0 ≤ z) {k : ℕ} (hx : ∀ i, badCount (X i) z ≤ k) :
    badCount (∑ i ∈ S, X i) (S.card*z) ≤ S.card*k := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty,card_empty,Nat.cast_zero,zero_mul,zero_mul,badCount_zero (by simp)]
  | @insert i S hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm _ z,Nat.succ_mul,add_comm _ k]
    exact (badCount_add _ _ hz (by positivity)).trans (Nat.add_le_add (hx i) ih)

theorem cover_count (U V : Square d) (hu : U ∈ unitary (Square d))
    (hd : 0 < d) (hz : 0 ≤ z) (h : ((s:ℝ)+1)*z < 1) :
    d ≤ s*badCount (half V) z + badCount (residual s U V) z := by
  let : NeZero d := ⟨hd.ne'⟩
  let A := fun i : Fin s => U^i.val * half V * (U^i.val)ᴴ
  have hA (i : Fin s) : badCount (A i) z ≤ badCount (half V) z := by
    have hl : ‖U^i.val‖ ≤ 1 :=
      (CStarRing.norm_of_mem_unitary ((unitary (Square d)).pow_mem hu i.val)).le
    exact badCount_contract _ hl (by rw [l2_opNorm_conjTranspose]; exact hl) hz
  have ha := additive_bound A univ hz hA
  rw [card_univ,Fintype.card_fin] at ha
  have hb : badCount (-(residual s U V)) z = badCount (residual s U V) z := by
    simpa using badCount_scalar (residual s U V) (c:=-1) (by norm_num) hz
  have hc := (badCount_add (∑ i, A i) (-(residual s U V))
    (mul_nonneg (Nat.cast_nonneg s) hz) hz).trans (Nat.add_le_add ha hb.le)
  have he : (∑ i, A i) + -(residual s U V) = 1 := by unfold A residual; abel
  rw [he,(projection_one d).badCount (by positivity) (by linarith),rank_one,Fintype.card_fin] at hc
  exact hc

end BoundaryDomains.CyclicCost
