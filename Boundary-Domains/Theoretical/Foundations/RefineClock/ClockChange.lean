import Theoretical.Foundations.RefineClock.BusySimulation

/-! # Two-sided changes of the busy beaver scale -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {M : Interpreter} {ρ σ : ℕ → ℕ}

theorem GrowthScale.after (hr : GrowthScale ρ) (hs : GrowthScale σ) :
    GrowthScale (fun n => ρ (σ n)) := by
  refine ⟨hr.1.comp hs.1,fun _ _ h => hr.2.1 (hs.2.1 h),fun k => ?_⟩
  obtain ⟨i,hi⟩ := hr.2.2 k
  obtain ⟨n,hn⟩ := hs.2.2 i
  exact ⟨n,hi.trans (hr.2.1 hn)⟩

theorem Universal.scales (h : Universal M) (hr : GrowthScale ρ) (hs : GrowthScale σ) :
    ∃ u v : ℕ → ℕ, GrowthScale u ∧ GrowthScale v ∧
      ∃ n₀, ∀ n ≥ n₀, clockBound M (u n) ≤ BB (ρ n) ∧ BB (σ n) ≤ clockBound M (v n) := by
  obtain ⟨a,ha,hlo⟩ := h.rescale standard_universal
  obtain ⟨b,hb,hhi⟩ := standard_universal.rescale h
  obtain ⟨n₀,hn⟩ := hr.2.2 (paddingScale a 0)
  refine ⟨_,_,(inverse_growth ha).after hr,(padding_growth hb).after hs,n₀,fun n h' =>
    ⟨?_,hhi (σ n)⟩⟩
  have hc := inverse_upper (hn.trans (hr.2.1 h')) (k:=inverseScale a (ρ n)) le_rfl
  exact (hlo _).trans (BB_mono hc)

end BoundaryDomains.Effective
