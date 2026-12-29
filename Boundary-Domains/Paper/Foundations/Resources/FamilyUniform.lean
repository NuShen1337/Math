import Theoretical.Foundations.Tables.FamilyLimits

/-! # A uniform modulus relative to any monotone lower baseline -/

noncomputable section
namespace BoundaryDomains.Family

open Filter Topology

variable (A : Family) {c : ℕ → ℝ} {z w : ℝ}

theorem gain_bdd (hc : Monotone c) (hz : 0 ≤ z) :
    BddAbove (Set.range fun d => A.f d z - c d) := by
  refine ⟨A.upper - c 0,Set.forall_mem_range.mpr fun d => ?_⟩
  exact sub_le_sub (A.bounds d z hz).2 (hc (Nat.zero_le d))

theorem finite_cap_control (η : ℝ) (hη : 0 < η) (N : ℕ) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ d ∈ Set.Iio N, A.f d z < A.localLimit d + η := by
  apply (eventually_all_finite (Set.finite_Iio N)).mpr
  intro d _
  obtain ⟨w,hw,hu⟩ := A.local_window (lt_add_of_pos_right (A.localLimit d) hη)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hw)] with z hz hzw
  exact (A.window d (Set.mem_Ioi.mp hz).le hw.le (Set.mem_Iio.mp hzw).le).trans_lt hu

theorem gain_lower (hc : Monotone c) (hbase : ∀ d, c d ≤ A.localLimit d) (hz : 0 < z) :
    max (A.limitValue - ⨆ d, c d) (⨆ d, A.localLimit d - c d) ≤ A.gain c z := by
  have hb : BddAbove (Set.range c) :=
    ⟨A.boundedValue,Set.forall_mem_range.mpr fun d => (hbase d).trans (A.local_le_bounded d)⟩
  have h (d : ℕ) : A.f d z - c d ≤ A.gain c z := le_ciSup (A.gain_bdd hc hz.le) d
  apply max_le
  · apply sub_le_iff_le_add.mpr
    refine (A.limit_le hz).trans (ciSup_le fun d => ?_)
    exact (sub_le_iff_le_add.mp (h d)).trans (add_le_add_right (le_ciSup hb d) _)
  · exact ciSup_le fun d => (sub_le_sub (A.local_le d hz) (le_refl (c d))).trans (h d)

theorem gain_limit (hc : Monotone c) (hbase : ∀ d, c d ≤ A.localLimit d) :
    Tendsto (A.gain c) (𝓝[>] 0)
      (𝓝 (max (A.limitValue - ⨆ d, c d) (⨆ d, A.localLimit d - c d))) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact ht.trans_le (A.gain_lower hc hbase hz)
  intro t ht
  obtain ⟨s,hs,hst⟩ := exists_between ht
  obtain ⟨hleft,hright⟩ := max_lt_iff.mp hs
  obtain ⟨N,hN⟩ := exists_lt_of_lt_ciSup (show A.limitValue-s < ⨆ d, c d from by linarith)
  obtain ⟨w,hw,hu⟩ := A.global_window (show A.limitValue < s + c N by linarith)
  have hb : BddAbove (Set.range fun d => A.localLimit d - c d) :=
    ⟨A.boundedValue-c 0,Set.forall_mem_range.mpr fun d =>
      sub_le_sub (A.local_le_bounded d) (hc (Nat.zero_le d))⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hw),
    A.finite_cap_control _ (sub_pos.mpr hright) N] with z hz hzw hN'
  refine lt_of_le_of_lt (ciSup_le fun d => ?_) hst
  rcases lt_or_ge d N with hd|hd
  · have hf := hN' d hd
    have hloc := le_ciSup hb d
    linarith
  · have hf := (A.window d (Set.mem_Ioi.mp hz).le hw.le (Set.mem_Iio.mp hzw).le).trans
      (A.le_allOrders d hw.le)
    linarith [hc hd]

theorem uniform_comparison :
    Tendsto (A.gain A.localLimit) (𝓝[>] 0) (𝓝 (A.limitValue-A.boundedValue)) ∧
    Tendsto (A.gain A.base) (𝓝[>] 0)
      (𝓝 (max (A.limitValue-A.exactValue) (⨆ d, A.localLimit d-A.base d))) := by
  refine ⟨?_,A.gain_limit (A.cap 0 le_rfl) A.base_le_local⟩
  have eq : (⨆ d, A.localLimit d - A.localLimit d) = 0 := by simp
  have h := A.gain_limit A.local_mono (fun d => le_rfl)
  rw [eq,max_eq_left (show 0 ≤ A.limitValue - ⨆ d, A.localLimit d from
    sub_nonneg.mpr A.three_values.2)] at h
  exact h

end BoundaryDomains.Family
