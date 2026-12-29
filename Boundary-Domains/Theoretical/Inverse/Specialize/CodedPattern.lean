import Statement.Inverse.Specialize.IndexSection
import Theoretical.Foundations.Oracle.FiniteSimulation
import Theoretical.Inverse.DiscountCode.HaltingPattern

/-! # One sequence of halting tests for every enumerator -/

namespace BoundaryDomains.Discount

open Effective

theorem listed_at (e : ℕ) : Lists Zero (listed e) :=
  halting_list.comp ((Run.const e).npair Run.id)

theorem listed_iff (E : ℕ → Prop) : Lists Zero E ↔ ∃ e, E = listed e := by
  constructor
  · intro h
    obtain ⟨e,hc⟩ := list_code h
    exact ⟨e,funext fun i => propext (hc i)⟩
  rintro ⟨e,rfl⟩
  exact listed_at e

theorem all_tags : Lists Zero tagged := by
  have h : Run Zero Nat.unpair := Run.id.unpair
  exact ((h.right.nmod (.const 2)).neqNat (.const 0)).lists.or
    (halting_list.comp (h.left.npair (h.right.ndiv (.const 2))))

theorem all_indices :
    ∃ f : ℕ → ℕ, Run Zero f ∧
      ∀ e i : ℕ, interlace (listed e) i ↔ Halt (f (Nat.pair e i)) := by
  obtain ⟨c,hc⟩ := list_code all_tags
  refine ⟨fun i => Nat.pair c i,(Run.const c).npair Run.id,fun e i => ?_⟩
  simpa only [tagged,Nat.unpair_pair] using hc (Nat.pair e i)

end BoundaryDomains.Discount
