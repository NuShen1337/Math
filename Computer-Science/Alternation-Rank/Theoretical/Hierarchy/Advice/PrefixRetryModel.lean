import Theoretical.Hierarchy.Advice.PrefixTesterModel
import Mathlib.Analysis.SpecificLimits.Basic

namespace NPOracle.PrefixSearch

variable {Ω : Type} (run : Ω → Option Bool)

/-- Evaluate at most k independent attempts, stopping on the first
verified bit. Exhausting the supplied tapes returns no answer. -/
def retry : (k : Nat) → (Fin k → Ω) → Option Bool
  | 0, _ => none
  | k+1, t =>
    match run (t 0) with
    | some b => some b
    | none => retry k (Fin.tail t)

variable [Fintype Ω]

noncomputable def unfinished (k : Nat) : ℝ :=
  (eventCount (Fin k → Ω) (fun t => retry run k t = none) : ℝ) /
    Fintype.card (Fin k → Ω)

/-- The tail sum counts the first attempt with probability one. -/
def ExpectedAtMost (bound : ℝ) : Prop :=
  ∃ c : ℝ, HasSum (unfinished run) c ∧ c ≤ bound

end NPOracle.PrefixSearch
