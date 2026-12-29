import Statement.Inverse.BlockRanks.RankTower
import Theoretical.Inverse.BlockRanks.EntryRank

/-! # The unnormalized matrix rank extends to the ultralimit -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R : Type} {d n m k a b l u : ℕ} {x y z : ℝ}

variable {D : Tower}

theorem count_range [Fintype J] (A : Matrix I J D.Rows) (i : D.index) :
    count A i ∈ Set.Icc (0:ℝ) (Fintype.card J) := by
  unfold count
  have h := rank_le_card_width (flat (panel A i))
  rw [Fintype.card_prod,Fintype.card_fin] at h
  have hd := D.pos i
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by exact_mod_cast h)⟩

theorem count_limit [Fintype J] (A : Matrix I J D.Rows) :
    Tendsto (count A) (D.ω : Filter D.index) (𝓝 (limUnder (D.ω : Filter D.index) (count A))) := by
  apply tendsto_nhds_limUnder
  have hb : Set.Icc (0:ℝ) (Fintype.card J) ∈ Ultrafilter.map (count A) D.ω :=
    Ultrafilter.mem_map.mpr (Eventually.of_forall (count_range A))
  obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hb
  exact ⟨z,by rwa [Ultrafilter.coe_map] at hz⟩

theorem count_diff [Fintype J] (A B : Matrix I J D.Rows) (i : D.index) :
    count A i ≤ count (A-B) i + count B i := by
  unfold count
  rw [← add_div,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (rows_diff (flat (panel A i)) (flat (panel B i)))

theorem count_small [Fintype I] [Fintype J] (A : Matrix I J D.Rows)
    (h : ∀ x y, D.null (A x y)) :
    Tendsto (count A) (D.ω : Filter D.index) (𝓝 0) := by
  have hs : Tendsto (fun i => ∑ x, ∑ y, ((A x y i).rank:ℝ)/D.ord i)
      (D.ω : Filter D.index) (𝓝 (∑ _ : I, ∑ _ : J, (0 : ℝ))) :=
    tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => h x y
  simp only [sum_const_zero] at hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun i => (count_range A i).1)
  intro i
  have he := div_le_div_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (entry_rank (panel A i))) (Nat.cast_nonneg (α := ℝ) (D.ord i))
  simp only [entryCost,Nat.cast_sum,Finset.sum_div] at he
  exact he

end BoundaryDomains.RankRing
