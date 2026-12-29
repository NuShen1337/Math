import Theoretical.Inverse.Obstruction.FloorQuota

/-! # The total quota loses at most one unit per vertex before normalization -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

theorem finite_quota [Fintype I] (hk : 0 < k) (hd : 0 < d)
    (P : Table I d) (hp : ∀ v, IsProjection (P v)) :
    ∃ q : I → Fin (k+1), (∀ v, (q v).val*d ≤ k*(P v).rank) ∧
      score P ≤ (∑ v, ((q v).val:ℝ)/k) + (Fintype.card I:ℝ)/k := by
  choose q hq he using fun v => quota_share hk hd (hp v)
  refine ⟨q,hq,?_⟩
  have hs := Finset.sum_le_sum (s:=univ) (fun v _ => he v)
  rw [Finset.sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one_div] at hs
  simpa only [score,totalRank,Nat.cast_sum,Finset.sum_div] using hs

end BoundaryDomains.RankRing
