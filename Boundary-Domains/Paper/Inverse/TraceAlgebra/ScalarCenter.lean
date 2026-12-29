import Paper.Inverse.TraceAlgebra.PermutationSum
import Paper.Inverse.TraceAlgebra.ProductLifts

/-! # The center of the fixed quotient consists of scalars -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology Matrix Program
open scoped Matrix.Norms.L2Operator
variable {V J : Type*} {ω : Filter ℕ}

open Unitary
variable {d : ℕ}

theorem centered_commutator (X : Square d) :
    ∃ U : unitary (Square d),
      hsSquare (X - mean X • (1 : Square d)) ≤ hsSquare (X*U.val-U.val*X) := by
  by_cases hd : d = 0
  · subst d
    exact ⟨1,le_of_eq (congrArg hsSquare (Subsingleton.elim _ _))⟩
  let : NeZero d := ⟨hd⟩
  have he : (X - mean X • (1 : Square d)).trace = 0 := by
    rw [trace_sub,trace_smul,trace_one,Fintype.card_fin,mean,smul_eq_mul,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd),sub_self]
  obtain ⟨U,hU⟩ := traceless_witness he
  refine ⟨U,?_⟩
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,sub_sub_sub_cancel_right] at hU
  exact hU

theorem central_deviation (A : SeqMat)
    (h : ∀ Y : Product ω, quotient ω A * Y = Y * quotient ω A) :
    Tendsto (fun n => hsSquare (A.val n - mean (A.val n) • (1 : Square n))) ω (𝓝 0) := by
  choose U hu using fun n => centered_commutator (A.val n)
  let B : SeqMat := ⟨fun n => (U n).val,1,fun n => frame_contraction (U n).property.1⟩
  have hb := h (quotient ω B)
  rw [← map_mul,← map_mul,quotient_eq] at hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => hs_nonneg _) hu

theorem center (w : Ultrafilter ℕ) (hw : (w : Filter ℕ) ≤ atTop)
    (X : Product w) (h : ∀ Y, X * Y = Y * X) :
    X = algebraMap ℂ _ (tau w X) := by
  obtain ⟨A,rfl⟩ := quotient_onto _ X
  have ha := central_deviation A h
  let z := tau w (quotient w A)
  have hb : Tendsto (fun n => ‖mean (A.val n) - z‖^2) (w : Filter ℕ) (𝓝 0) := by
    simpa [z] using ((tau_limit w A).sub_const z).norm.pow 2
  have hc := (ha.const_mul 2).add (hb.const_mul 2)
  rw [mul_zero,add_zero] at hc
  rw [← (quotient (w : Filter ℕ)).commutes,quotient_eq]
  unfold null
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall fun _ => hs_nonneg _)
  filter_upwards [(eventually_gt_atTop 0).filter_mono hw] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  rw [Algebra.algebraMap_eq_smul_one]
  change hsSquare (A.val n - z • (1 : Square n)) ≤ _
  have he : A.val n - z • (1 : Square n) = (A.val n - mean (A.val n) • (1 : Square n)) +
      (mean (A.val n) - z) • (1 : Square n) := by
    rw [sub_smul,sub_add_sub_cancel]
  rw [he]
  exact (hs_sum_le _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hs_op hn (by rw [norm_smul,norm_one,mul_one])) (by norm_num)))

end BoundaryDomains.Tracial
