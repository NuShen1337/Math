import Theoretical.Inverse.Specialize.CodedPattern
import Theoretical.Inverse.Specialize.SelectContest
import Theoretical.Inverse.ArenaTransfer.HaltingContests

/-! # Fixing a finite program before either enumerable set is chosen -/

namespace BoundaryDomains.Discount

open Effective Controller Counter
open scoped Classical

theorem contest_indices (hm : MIPHalting) :
    ∃ P : Template, ∀ e, ∃ (T : ℕ → ℕ) (L : ℕ → Contest) (b : ℕ → Bool),
      Run Zero T ∧ Run Zero (fun i => (L i).slots) ∧
      GamePrint (printer (P.atIndex e)) T L ∧
      (∀ i, (i+2)^3*(T i+1) ≤ T (i+1)) ∧
      (∀ i, b i=true ↔ interlace (listed e) i) ∧ (∀ i, (L i).Decides (b i)) := by
  obtain ⟨f,hf,he⟩ := all_indices
  obtain ⟨L,hl,hL⟩ := halting_contests hm hf
  obtain ⟨P,hP⟩ := contest_template hl
  refine ⟨P,fun e => ?_⟩
  obtain ⟨T,ht,hg,hs⟩ := hP e
  have hr : Run Zero (fun i : ℕ => Nat.pair e i) := (Run.const e).npair Run.id
  exact ⟨T,sectionAt L e,fun i => decide (Halt (f (Nat.pair e i))),ht,
    (slots_run hl).comp hr,hg,hs,fun i => (decide_eq_true_iff).trans (he e i).symm,
    fun i => hL (Nat.pair e i)⟩

end BoundaryDomains.Discount
