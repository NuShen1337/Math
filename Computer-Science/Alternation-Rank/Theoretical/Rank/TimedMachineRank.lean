import Theoretical.Machines.Core.TimedMachine

namespace NPOracle

open StateTransition

/-- A decreasing natural-valued measure bounds the number of actual
machine transitions before the designated halt condition. -/
theorem timed_run_of_rank {α : Type} (step : α → Option α) (rank : α → Nat) (halted : α → Prop)
    (progress : ∀ a, ¬halted a → ∃ b, step a = some b)
    (decreases : ∀ a b, step a = some b → rank b < rank a) (a : α) :
    ∃ b, Nonempty (EvalsToInTime step a (some b) (rank a)) ∧ halted b := by
  classical
  by_cases done : halted a
  · exact ⟨a, ⟨⟨⟨0, rfl⟩, Nat.zero_le _⟩⟩, done⟩
  · obtain ⟨next, advances⟩ := progress a done
    have drops := decreases a next advances
    obtain ⟨b, ⟨run⟩, stopped⟩ := timed_run_of_rank step rank halted progress decreases next
    have one : EvalsToInTime step a (some next) 1 := ⟨⟨1, advances⟩, le_rfl⟩
    have all := EvalsToInTime.trans step 1 (rank next) a next (some b) one run
    exact ⟨b, ⟨⟨all.toEvalsTo, all.steps_le_m.trans (by omega)⟩⟩, stopped⟩
termination_by rank a

end NPOracle
