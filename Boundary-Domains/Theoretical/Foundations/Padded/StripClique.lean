import Theoretical.Foundations.Padded.PeelBlock
import Theoretical.Foundations.Tables.Endpoints

/-! # A clique on a complete join costs one unit per rank removed -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

variable [Fintype V]

theorem strip_ranks (s : Finset W) {M : Table (V ⊕ W) d}
    (h : Fits .complex (graphJoin X (⊤ : SimpleGraph W)).Adj z M)
    (hz : 0 ≤ z) (hc : (s.card:ℝ)*z ≤ 1/2)
    (ht : envelope .complex X.Adj (z/(1-s.card*z)) ≤ t) :
    (totalRank (fun v => M (.inl v)):ℝ) + t * ∑ j ∈ s, ((M (.inr j)).rank:ℝ) ≤ t*d := by
  induction s using Finset.induction_on generalizing d z with
  | empty =>
    simp only [card_empty,Nat.cast_zero,zero_mul,sub_zero,div_one] at ht
    rw [sum_empty,mul_zero,add_zero]
    exact (rank_le_envelope (fits_join_iff.mp h).1).trans
      (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
  | @insert j s hj ih =>
    rw [card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one] at hc ht
    obtain ⟨hu,hz',hc',hw⟩ := peel_step hz hc
    obtain ⟨N,hn,hr⟩ := remove_one h hz hu j
    have ih' := ih hn hz' hc' (hw.symm ▸ ht)
    have h₁ : totalRank (fun v => N (.inl v)) = totalRank (fun v => M (.inl v)) :=
      sum_congr rfl fun v _ => hr _ (by simp)
    have h₂ : (∑ w ∈ s, ((N (.inr w)).rank:ℝ)) = ∑ w ∈ s, ((M (.inr w)).rank:ℝ) := by
      apply sum_congr rfl
      intro w hw'
      rw [hr _ (fun e => hj (Sum.inr.inj e ▸ hw'))]
    rw [h₁,h₂] at ih'
    have ht' : ((M (.inr j)).rank:ℝ) + (1-M (.inr j)).rank = d := by
      exact_mod_cast Residual.complement_rank (h.proj (.inr j))
    rw [sum_insert hj]
    nlinarith [congrArg (fun x : ℝ => t*x) ht']

theorem strip_cap [Fintype W] (hz : 0 ≤ z) (hc : (Fintype.card W:ℝ)*z ≤ 1/2)
    (ht : envelope .complex X.Adj (z/(1-Fintype.card W*z)) ≤ t) (ht' : 1 ≤ t) :
    envelope .complex (graphJoin X (⊤ : SimpleGraph W)).Adj z ≤ t := by
  refine envelope_le hz fun d hd M h => ?_
  have he := strip_ranks (univ : Finset W) h hz (by simpa using hc) (by simpa using ht)
  apply (div_le_iff₀ (by positivity : 0 < (d:ℝ))).mpr
  rw [totalRank,Fintype.sum_sum_type,Nat.cast_add]
  apply le_trans _ he
  apply add_le_add (le_refl _)
  rw [Nat.cast_sum]
  exact le_mul_of_one_le_left (sum_nonneg fun _ _ => Nat.cast_nonneg _) ht'

end BoundaryDomains.Saturation
