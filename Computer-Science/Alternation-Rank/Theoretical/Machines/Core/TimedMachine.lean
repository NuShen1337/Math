import Mathlib.Computability.StateTransition

namespace NPOracle

open StateTransition

private theorem map_steps {α β : Type} {f : α → Option α} {g : β → Option β} (image : α → β)
    (step : ∀ a b, f a = some b → g (image a) = some (image b)) (k : Nat) {a b : α}
    (h : (fun q : Option α => q.bind f)^[k] (some a) = some b) :
    (fun q : Option β => q.bind g)^[k] (some (image a)) = some (image b) := by
  induction k generalizing a b with
  | zero =>
    change some a = some b at h
    cases h
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (fun q : Option α => q.bind f)^[k] (f a) = some b at h
    change (fun q : Option β => q.bind g)^[k] (g (image a)) = some (image b)
    cases hs : f a with
    | none =>
      rw [hs, Function.iterate_fixed (f := fun q : Option α => q.bind f) rfl] at h
      cases h
    | some c =>
      rw [hs] at h
      rw [step a c hs]
      exact ih h

/-- A step-preserving embedding also preserves the clock of every run
that ends at a configuration, even if the enclosing machine keeps running. -/
theorem map_timed_run {α β : Type} {f : α → Option α} {g : β → Option β} {a b : α}
    {bound : Nat} (image : α → β) (step : ∀ a b, f a = some b → g (image a) = some (image b))
    (run : Nonempty (EvalsToInTime f a (some b) bound)) :
    Nonempty (EvalsToInTime g (image a) (some (image b)) bound) := by
  obtain ⟨h⟩ := run
  exact ⟨⟨⟨h.steps, map_steps image step h.steps h.evals_in_steps⟩, h.steps_le_m⟩⟩

/-- A clocked run that ends at a configuration also witnesses ordinary reachability. -/
theorem reaches_of_evalsTo {α : Type} (f : α → Option α) {a b : α} (run : EvalsTo f a (some b)) : Reaches f a b := by
  obtain ⟨n, h⟩ := run
  induction n generalizing a with
  | zero =>
    change some a = some b at h
    cases h
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    change (fun q : Option α => q.bind f)^[n] (f a) = some b at h
    cases hs : f a with
    | none =>
      rw [hs, Function.iterate_fixed (f := fun q : Option α => q.bind f) rfl] at h
      cases h
    | some next =>
      rw [hs] at h
      exact Relation.ReflTransGen.head (by change f a = some next; exact hs) (ih h)

end NPOracle
