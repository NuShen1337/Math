import Theoretical.Inverse.Shortening.ReadMean
import Theoretical.Inverse.Shortening.FinishWire
import Theoretical.Inverse.Words.ChainTotal

/-! # Both threshold inequalities for one equation -/

noncomputable section
namespace BoundaryDomains.Short

open Matrix Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U I J : Type} {d : ℕ} {F : Coeff} {t s : ℝ} {X : Table V d}

variable [Fintype I] (S : I → Term V)

theorem readPrice_nonneg [IndexOrder I] : 0 ≤ readPrice S := by
  have h := scale_pos S
  exact add_nonneg (by positivity) (wordPrice_nonneg S)

theorem buildPrice_pos : 0 < buildPrice S := by
  exact mul_pos (by norm_num) (scale_pos S)

theorem equation_read [IndexOrder I] (hx : Feasible F X) (T : Table (circuit S).Aux d) (ht : 0 ≤ t) :
    badCount (original S X) (readPrice S*t) ≤ (circuit S).charge X T t := by
  change Table (Bundle (chains S) ⊕ (average S).network.Aux) d at T
  obtain ⟨Y,U,rfl⟩ := split_input T
  change _ ≤ (finish (average S).network (aggregate (chains S))).charge X (joined Y U) t
  rw [finish_charge,readPrice,add_mul]
  have h := scale_pos S
  exact (count_cancel _ _ (by positivity) (mul_nonneg (wordPrice_nonneg S) ht)).trans
    (Nat.add_le_add (read_mean S (joined X Y) U ht) (chains_error S hx Y ht))

theorem equation_build [IndexOrder I] (hx : Feasible .complex X) (ht : 0 ≤ t) :
    ∃ T : Table (circuit S).Aux d, Feasible .complex T ∧
      (circuit S).charge X T (buildPrice S*t) ≤ badCount (original S X) t := by
  obtain ⟨Y,hy,hv,he⟩ := chains_exact S hx
  obtain ⟨U,hu,hw,hq⟩ := tree_exact (average S) (joined_feasible hx hy)
  refine ⟨joined Y U,joined_feasible hy hu,?_⟩
  have hs := mul_nonneg (buildPrice_pos S).le ht
  change (finish (average S).network (aggregate (chains S))).charge X (joined Y U) _ ≤ _
  rw [finish_charge,hq _ hs,he _ hs,add_zero,add_zero,hw,average_value,hv]
  exact scale_output S _ ht

theorem equation_size [IndexOrder I] :
    (circuit S).rows.length ≤ 1 + depth (multiplicity S) * Fintype.card I +
       ∑ i, (S i).2.length ∧
    Fintype.card (circuit S).Aux ≤ (∑ i, (S i).2.length) +
       2 * (depth (multiplicity S) * Fintype.card I) := by
  obtain ⟨hr,hc⟩ := finish_size (average S).network (aggregate (chains S))
  rw [circuit,hr,hc,bundle_length,(tree_size _).1,(tree_size _).2]
  have h : (average S).count ≤ depth (multiplicity S) * Fintype.card I := balanced_count _ _
  constructor
  · exact Nat.add_le_add (Nat.add_le_add_left h 1) (Finset.sum_le_sum fun i _ =>
      (chain_size (S i).2).1.le)
  · apply Nat.add_le_add _ (Nat.mul_le_mul_left 2 h)
    rw [show Fintype.card (Bundle (chains S)) = ∑ i, Fintype.card (chains S i).Aux from
      Fintype.card_sigma]
    exact Finset.sum_le_sum fun i _ => (chain_size (S i).2).2.le

end BoundaryDomains.Short
