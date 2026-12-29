import Theoretical.Foundations.StackLower.StackIteration
import Theoretical.Foundations.StackLower.StackGuardSteps
import Theoretical.Foundations.StackLower.StackDataSteps

/-! # Exact simulation of the execution relation with any continuation -/

namespace BoundaryDomains.Bounded.Stack

open Finset Turing TM2

variable {L : Layout} {s t u : Store} {i j k l : ℕ} {p q : Command}
  {b : Bool} {a : Option Bool} {w : List Command}

theorem Runs.simulate (h : Runs p s t k) (hmax : p.largest ≤ L.last)
    (hsite : p.sites w ⊆ L.places) :
    L.after k (L.atSite (p :: w) s) = some (L.atSite w t) := by
  induction h generalizing w with
  | pass s =>
    rw [Command.sites,singleton_subset_iff] at hsite
    exact Layout.after_one (Layout.pass_step hsite s)
  | push s i b =>
    rw [Command.sites,singleton_subset_iff] at hsite
    exact Layout.after_one (Layout.push_step hsite hmax s)
  | pop s i =>
    rw [Command.sites,singleton_subset_iff] at hsite
    exact Layout.after_one (Layout.pop_step hsite hmax s)
  | read s i j =>
    rw [Command.sites,singleton_subset_iff] at hsite
    rw [Command.largest,max_le_iff] at hmax
    exact Layout.after_one (Layout.copy_step hsite hmax.1 hmax.2 s)
  | @seq p q s t u k l _ _ ih ig =>
    rw [Command.sites,insert_subset_iff,union_subset_iff] at hsite
    rw [Command.largest,max_le_iff] at hmax
    exact Layout.after_add (Layout.after_two (Layout.seq_step hsite.1 s)
      (ih hmax.1 hsite.2.1)) (ig hmax.2 hsite.2.2)
  | @branch p q s t i k a _ ih =>
    rw [Command.sites,insert_subset_iff,union_subset_iff] at hsite
    rw [Command.largest,max_le_iff,max_le_iff] at hmax
    refine Layout.after_two (Layout.branch_step hsite.1 hmax.1 s) (ih ?_ ?_)
    · split
      · exact hmax.2.1
      · exact hmax.2.2
    · split
      · exact hsite.2.1
      · exact hsite.2.2
  | done he =>
    rw [Command.sites,insert_subset_iff] at hsite
    rw [Command.largest,max_le_iff] at hmax
    exact Layout.after_one (Layout.done_step hsite.1 hmax.1 he)
  | next hn _ _ ih ig =>
    have hu := ig hmax hsite
    rw [Command.sites,insert_subset_iff] at hsite
    rw [Command.largest,max_le_iff] at hmax
    exact Layout.after_add (Layout.after_two (Layout.repeat_step hsite.1 hmax.1 hn)
      (ih hmax.2 hsite.2)) hu

theorem Runs.finish (h : Runs p s t k) :
    p.layout.after (k+1) (p.layout.atSite [p] s) = some (p.layout.stopped t) := by
  exact Layout.after_add (h.simulate le_rfl (Finset.Subset.refl _))
    (Layout.after_one (Layout.last_step _ _))

end BoundaryDomains.Bounded.Stack
