import Theoretical.Foundations.Busy.ShiftProgram
import Paper.Foundations.Busy.BaseCheck
import Theoretical.Foundations.Busy.BusyInstances

/-! # A halting program forces every short-order test on its own graph to fail -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

variable {A B C D : Type} [Alphabet A] [Alphabet B] [Alphabet C] [Alphabet D]
  {X Y : Oracle} {p q : A → Prop} {f : A → B} {g : A → C}

open FiniteTest

variable {F : Samples}

theorem Separated.reflection (h : Separated F) (q : Computes Zero query) :
    ∃ c, ∀ e, Halt e → Halt (Nat.pair c e) ∧
      ∀ d ≤ elapsed e, ¬F.test (Nat.pair c e) d := by
  obtain ⟨c,hc⟩ := h.toUniform.reflect_program q
  refine ⟨c,fun e he => ?_⟩
  have hp : Halt (Nat.pair c e) := by
    by_contra hx
    exact hx ((hc e).mpr ⟨elapsed e,finish_time he,fun _ _ hd => hx (h.signal hd)⟩)
  obtain ⟨t,ht,he'⟩ := (hc e).mp hp
  have le : elapsed e ≤ t := Nat.sInf_le (s:={u | Finishes e u}) ht
  exact ⟨hp,fun d hd => he' d (hd.trans le)⟩

theorem Separated.hard_padding (h : Separated F) (q : Computes Zero query) :
    ∃ c, ∀ e, Halt e → ∀ n, F.overhead c e ≤ n → elapsed e < F.D .near n := by
  obtain ⟨c,hc⟩ := h.reflection q
  refine ⟨c,fun e he n hn => ?_⟩
  obtain ⟨h1,h2⟩ := max_le_iff.mp hn
  obtain ⟨hp,hs⟩ := hc e he
  exact lt_of_not_ge (fun he' => hs _ ((first_le_maximum
    (generated F h1 h2)).trans he') (h.first_signal h2 hp))

end BoundaryDomains.Effective
