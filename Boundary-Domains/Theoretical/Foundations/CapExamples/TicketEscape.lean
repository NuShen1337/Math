import Theoretical.Foundations.CapExamples.TicketLimits

/-! # The actual escaping targets depend on whether the upper offer is attained -/

noncomputable section
namespace BoundaryDomains.Tickets

open Filter Topology

variable {lo hi : ℕ → ℝ} {m n d : ℕ} {z t : ℝ}

theorem target (hh : Monotone hi) (t : ℝ) :
    t ∈ (offers lo hi).escape ↔ (∀ n, lo n < t) ∧ ∃ n, t ≤ hi n := by
  constructor
  · rintro ⟨h,h'⟩
    have hl (n : ℕ) : lo n < t := by
      obtain ⟨z,hz,fail⟩ := h' n
      exact fail (false,n) le_rfl hz.le
    refine ⟨hl,?_⟩
    obtain ⟨⟨b,k⟩,_,hk⟩ := h 1 one_pos
    cases b
    · exact ((hl k).not_ge hk).elim
    · exact ⟨k,hk⟩
  rintro ⟨hl,n,hn⟩
  constructor
  · intro z hz
    obtain ⟨k,hk⟩ := small hz
    exact ⟨(true,max n k),(decreasing (le_max_right _ _)).trans hk.le,
      hn.trans (hh (le_max_left _ _))⟩
  intro d
  refine ⟨radius d/2,half_pos (radius_pos _),?_⟩
  rintro ⟨b,k⟩ hc he
  cases b
  · exact hl k
  · exact ((half_lt_self (radius_pos d)).not_ge
      ((decreasing (Nat.le_of_succ_le_succ hc)).trans he)).elim

theorem below_top :
    (∃ n, t ≤ growing n) ↔ t < 1 := by
  obtain ⟨_,_,hu,htop⟩ := growing_bounds
  constructor
  · rintro ⟨n,hn⟩
    exact hn.trans_lt (hu n)
  · intro ht
    obtain ⟨n,hn⟩ := small (sub_pos.mpr ht)
    exact ⟨n,(lt_sub_comm.mp hn).le⟩

end BoundaryDomains.Tickets
