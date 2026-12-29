import Statement.Foundations.AdaptiveQueries.DecisionPaths

/-! # Correctness of both search procedures at all integer bounds -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Finset

variable {read : ℕ → Bool} {target top : ℕ}

theorem parallel_rank (hu : target ≤ top)
    (h : ∀ k ≤ top, read k = true ↔ k ≤ target) :
    largestAccepted top read = target := by
  apply le_antisymm
  · apply Finset.sup_le
    intro k hk
    obtain ⟨hk,ha⟩ := mem_filter.mp hk
    exact (h k (Nat.le_of_lt_succ (mem_range.mp hk))).mp ha
  exact Finset.le_sup (f := id) (mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hu),(h target hu).mpr le_rfl⟩)

theorem probes_interval (hu : target ≤ top)
    (h : ∀ k ≤ top, read k = true ↔ k ≤ target) (fuel base : ℕ)
    (hl : base ≤ target) (hr : target < base + 2^fuel) :
    let result := rankProbes read top fuel base
    result.1 = target ∧ result.2.length ≤ fuel ∧
    ∀ k ∈ result.2, base < k ∧ k ≤ top := by
  induction fuel generalizing base with
  | zero =>
    simp only [pow_zero] at hr
    simp [rankProbes,show base = target by omega]
  | succ fuel ih =>
    rw [pow_succ] at hr
    let k := base + 2^fuel
    have hk : base < k := Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
    by_cases ht : k ≤ top
    · let next := if read k then k else base
      have hs : base ≤ next ∧ next ≤ target ∧ target < next + 2^fuel := by
        simp only [next,h k ht]
        unfold k
        split <;> omega
      obtain ⟨hx,hd,hp⟩ := ih next hs.2.1 hs.2.2
      rw [rankProbes]
      simp only [← show k = base + 2^fuel from rfl,ite_eq_left ht]
      change (rankProbes read top fuel next).1 = target ∧
        (k :: (rankProbes read top fuel next).2).length ≤ fuel+1 ∧ _
      refine ⟨hx,Nat.succ_le_succ hd,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hm
      · exact ⟨hk,ht⟩
      exact ⟨hs.1.trans_lt (hp v hm).1,(hp v hm).2⟩
    have hl' : target < base + 2^fuel := hu.trans_lt (lt_of_not_ge ht)
    obtain ⟨hx,hd,hp⟩ := ih base hl hl'
    rw [rankProbes]
    simp only [← show k = base + 2^fuel from rfl,ite_eq_right ht]
    exact ⟨hx,Nat.le_succ_of_le hd,hp⟩

theorem adaptive_rank (hu : target ≤ top)
    (h : ∀ k ≤ top, read k = true ↔ k ≤ target) :
    let fuel := Nat.clog 2 (top+1)
    let result := rankProbes read top fuel 0
    result.1 = target ∧ result.2.length ≤ fuel ∧
    ∀ k ∈ result.2, 0 < k ∧ k ≤ top := by
  apply probes_interval hu h _ _ (Nat.zero_le _)
  rw [zero_add]
  exact (Nat.lt_succ_of_le hu).trans_le (Nat.le_pow_clog (by decide : 1 < 2) _)

end BoundaryDomains.FiniteTest
