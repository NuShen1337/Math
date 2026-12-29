import Theoretical.Foundations.BusyScales.GraphSizeShift
import Paper.Foundations.Busy.ReflectionLength

/-! # Busy Beaver is a strict lower bound after changing size -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

variable {F : Samples}

theorem BB_strict {k d : ℕ} (hd : 1 < d)
    (h : ∀ e, length e ≤ k → Halt e → elapsed e < d) : BB k < d := by
  have hs : BB k ≤ d-1 := by
    apply BB_bound (by omega)
    intro e he
    by_cases h' : Halt e
    · have hh := h _ he h'
      omega
    · rw [elapsed_none h']
      exact Nat.zero_le _
  omega

theorem positive_runtime : ∃ e, Halt e ∧ 1 < elapsed e := by
  obtain ⟨c,hc⟩ := compute_time (Run.const 1)
  have h := hc 0
  refine ⟨_,?_,h⟩
  by_contra h'
  rw [elapsed_none h'] at h
  exact Nat.not_lt_zero _ h

theorem Separated.lower_change (h : Separated F) (q : Computes Zero query) :
    ∃ u, Run Zero u ∧ ∃ n₀, ∀ n ≥ n₀, BB (inverseScale u n) < F.D .near n := by
  obtain ⟨c,hc⟩ := h.hard_padding q
  obtain ⟨e,he,ht⟩ := positive_runtime
  refine ⟨F.overhead c,h.toUniform.overhead_run c,
    max (paddingScale (F.overhead c) 0) (F.overhead c e), fun n hn => ?_⟩
  apply BB_strict (ht.trans (hc e he n (le_of_max_le_right hn)))
  intro j hj hhalt
  exact hc j hhalt n (max_le_iff.mpr (room_for_index (le_of_max_le_left hn) hj))

end BoundaryDomains.Effective
