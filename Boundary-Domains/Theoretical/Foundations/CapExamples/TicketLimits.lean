import Theoretical.Foundations.CapExamples.TicketValues

/-! # The two limiting readings of the finite offers -/

noncomputable section
namespace BoundaryDomains.Tickets

open Filter Topology

variable {lo hi : ℕ → ℝ} {m n d : ℕ} {z t : ℝ}

theorem readings {A : Family} (h : A.f = value lo hi) (hh : Monotone hi)
    (hs : ∀ n, lo n ≤ hi n) (h1 : ∀ n, hi n ≤ 1) :
    A.boundedValue = ⨆ n, lo n ∧ A.limitValue = ⨆ n, hi n := by
  have hlocal (d : ℕ) : A.localLimit d = lo d := by
    have hd := radius_pos d
    refine le_antisymm ((A.local_le d (half_pos hd)).trans ?_)
      (le_trans ?_ (A.base_le_local d))
    · rw [h,value,ite_eq_right (half_lt_self hd).not_ge]
    · rw [Family.base,h,value,ite_eq_right hd.not_ge]
  have hb : BddAbove (Set.range hi) := ⟨1,Set.forall_mem_range.mpr h1⟩
  constructor
  · rw [Family.boundedValue,funext hlocal]
  · refine le_antisymm ((A.limit_le zero_lt_one).trans (ciSup_le fun n => ?_))
      (ciSup_le fun n => le_ciInf fun z => ?_)
    · rw [h,value]
      split
      · exact le_ciSup hb n
      · exact (hs n).trans (le_ciSup hb n)
    · obtain ⟨k,hk⟩ := small (Set.mem_Ioi.mp z.property)
      apply le_trans _ (A.le_allOrders (max k n) z.property.le)
      rw [h,value,ite_eq_left ((decreasing (le_max_left _ _)).trans hk.le)]
      exact hh (le_max_right _ _)

theorem growing_bounds :
    Monotone growing ∧ (∀ n, 0 ≤ growing n) ∧ (∀ n, growing n < 1) ∧
      (⨆ n, growing n) = 1 := by
  have hu : ∀ n, growing n < 1 := fun n => sub_lt_self _ (radius_pos n)
  have hm : Monotone growing := fun _ _ h => sub_le_sub_left (decreasing h) _
  have hb : BddAbove (Set.range growing) := ⟨1,Set.forall_mem_range.mpr fun n => (hu n).le⟩
  refine ⟨hm,fun n => ?_,hu,le_antisymm (ciSup_le fun n => (hu n).le) ?_⟩
  · simpa [growing,radius] using hm (Nat.zero_le n)
  by_contra! ht
  obtain ⟨n,hn⟩ := small (sub_pos.mpr ht)
  exact (show (⨆ n, growing n) < growing n from lt_sub_comm.mp hn).not_ge (le_ciSup hb n)

end BoundaryDomains.Tickets
