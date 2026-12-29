import Theoretical.Inverse.CostSwitching.FieldCornerRank
import Theoretical.Foundations.Corners.JoinTables
import Theoretical.Foundations.Clipping.IndependentValues

/-! # The largest projection on the independent side bounds the remaining dimension -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock Factor
open scoped Classical

variable {V W U : Type} [Fintype V] [Fintype W] [Fintype U]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k M : ℕ}

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator

theorem field_join_score (hm : 0 < M) (hg : strict F G.Adj ≤ M)
    {T : Table (V ⊕ Fin M) d}
    (h : Fits F (graphJoin G (Clip.isolated M)).Adj 0 T) (hd : 0 < d) :
    score T ≤ M := by
  obtain ⟨hl,hr,hc⟩ := fits_join_iff.mp h
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun j => (T (.inr j)).rank)
    ⟨⟨0,hm⟩,mem_univ _⟩
  let R := T (.inr a)
  have hp : IsProjection R := hr.proj a
  have hR : Entries F R := hr.coeff a
  have hs (i) : (1-R)*T (.inl i) = T (.inl i) := by
    have he : R*T (.inl i) = 0 := by
      apply norm_le_zero_iff.mp
      rw [norm_reverse hp (hl.proj i)]
      exact hc i a
    rw [Matrix.sub_mul,Matrix.one_mul,he,sub_zero]
  have hx := (field_support_bound (Residual.complement hp) ((Entries.one F).sub hR) hl hs).trans
    (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _))
  have hy : totalRank (fun j => T (.inr j)) ≤ M * R.rank := by
    refine (sum_le_card_nsmul _ _ _ (fun i hi => ha i hi)).trans_eq ?_
    simp [R]
  have h' : totalRank (fun i => T (.inl i)) ≤ M * (1-R).rank := by exact_mod_cast hx
  rw [score,div_le_iff₀ (by positivity)]
  have he : totalRank T ≤ M * d := by
    rw [totalRank,Fintype.sum_sum_type]
    exact (Nat.add_le_add h' hy).trans_eq (by
      rw [← Nat.left_distrib,add_comm _ R.rank,Residual.complement_rank hp])
  exact_mod_cast he

end BoundaryDomains.Joint
