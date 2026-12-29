import Statement.Foundations.CapExamples.Tickets
import Theoretical.Foundations.Tables.FamilyLimits

/-! # The optimum of the two offers under a fixed integer cap -/

noncomputable section
namespace BoundaryDomains.Tickets

open Filter Topology

variable {lo hi : ℕ → ℝ} {m n d : ℕ} {z t : ℝ}

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem decreasing : Antitone radius := by
  intro i j h
  exact one_div_le_one_div_of_le (by positivity : (0:ℝ) < i + 1)
    (by exact_mod_cast Nat.add_le_add_right h 1)

theorem small (hz : 0 < z) : ∃ n, radius n < z :=
  exists_nat_one_div_lt hz

theorem offer_bound (hl : Monotone lo) (hh : Monotone hi) (hs : ∀ n, lo n ≤ hi n)
    (d : ℕ) (hz : 0 ≤ z) :
    IsGreatest {s | ∃ p, (offers lo hi).cost p ≤ d+1 ∧ (offers lo hi).error p ≤ z ∧
      (offers lo hi).score p = s} (value lo hi d z) := by
  constructor
  · unfold value
    split
    · exact ⟨(true,d),le_rfl,by assumption,rfl⟩
    · exact ⟨(false,d),le_rfl,hz,rfl⟩
  · rintro _ ⟨⟨b,n⟩,hc,he,rfl⟩
    have hn : n ≤ d := Nat.le_of_succ_le_succ hc
    cases b
    · change lo n ≤ value lo hi d z
      unfold value
      split
      · exact (hl hn).trans (hs d)
      · exact hl hn
    · change hi n ≤ value lo hi d z
      rw [value,ite_eq_left ((decreasing hn).trans he)]
      exact hh hn

theorem sample_family (hl : Monotone lo) (hh : Monotone hi) (hs : ∀ n, lo n ≤ hi n)
    (h0 : ∀ n, 0 ≤ lo n) (h1 : ∀ n, hi n ≤ 1) :
    ∃ A : Family, A.f = value lo hi := by
  refine ⟨⟨value lo hi,0,1,?_,?_,?_⟩,rfl⟩
  · intro d z _
    unfold value
    split
    · exact ⟨(h0 d).trans (hs d),h1 d⟩
    · exact ⟨h0 d,(hs d).trans (h1 d)⟩
  · intro z hz d n hd
    obtain ⟨p,hc,he,hv⟩ := (offer_bound hl hh hs d hz).1
    exact (offer_bound hl hh hs n hz).2 ⟨p,hc.trans (Nat.succ_le_succ hd),he,hv⟩
  · intro d z hz w hw hzw
    obtain ⟨p,hc,he,hv⟩ := (offer_bound hl hh hs d hz).1
    exact (offer_bound hl hh hs d hw).2 ⟨p,hc,he.trans hzw,hv⟩

end BoundaryDomains.Tickets
