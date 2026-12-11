import Theoretical.Machines.Core.ClockedTM2BudgetModel
import Theoretical.Machines.Core.BinaryWord

namespace NPOracle.ClockedTM2Budget

open NondeterministicTime BinaryWord

variable {S Choice : Type} {step : Choice → S → Option S}

theorem transition_decompose (choice : Choice) {a b : Configuration S}
    (move : transition step choice a = some b) :
    step choice a.state = some b.state ∧ decrement a.fuel = some b.fuel := by
  unfold transition at move
  cases fuel : decrement a.fuel with
  | none => simp [fuel] at move
  | some remainder =>
    cases state : step choice a.state with
    | none => simp [fuel, state] at move
    | some next =>
      simp only [fuel, state, bind, Option.bind_some, Option.pure_def, Option.some.injEq] at move
      subst b
      exact ⟨rfl, rfl⟩

/-- Project a fuel-limited run to the original machine. Its precise
macro-step count is the number of units spent. -/
theorem run_projects {a b : Configuration S} {time : Nat} (run : Run (transition step) a time b) :
    Run step a.state time b.state ∧ littleValue b.fuel + time = littleValue a.fuel ∧
      b.fuel.length = a.fuel.length := by
  induction run with
  | refl a => exact ⟨.refl _, Nat.add_zero _, rfl⟩
  | step choice move tail ih =>
    obtain ⟨original, fuel⟩ := transition_decompose (step := step) choice move
    obtain ⟨length, spent⟩ := decrement_some fuel
    exact ⟨.step choice original ih.1, by omega, ih.2.2.trans length⟩

theorem run_lifts {a b : S} {time : Nat} (run : Run step a time b)
    (fuel : List Bool) (enough : time ≤ littleValue fuel) :
    ∃ remainder, Run (transition step) ⟨a, fuel⟩ time ⟨b, remainder⟩ := by
  induction run generalizing fuel with
  | refl a => exact ⟨fuel, .refl _⟩
  | @step a b c ticks choice move tail ih =>
    cases hd : decrement fuel with
    | none =>
      have zero := (decrement_none fuel).mp hd
      omega
    | some remainder =>
      have spent := (decrement_some hd).2
      obtain ⟨final, traced⟩ := ih remainder (by omega)
      refine ⟨final, .step choice (b := ⟨b, remainder⟩) ?_ traced⟩
      simp [transition, hd, move]

theorem no_step_after_exhaustion (choice : Choice) (a : Configuration S) (empty : littleValue a.fuel = 0) :
    transition step choice a = none := by
  simp [transition, (decrement_none a.fuel).mpr empty]

end NPOracle.ClockedTM2Budget
