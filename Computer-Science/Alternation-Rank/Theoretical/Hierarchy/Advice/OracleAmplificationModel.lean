import Theoretical.Witness.ProbabilityModel

open scoped BigOperators

namespace NPOracle

/-- The number of failed repetitions on a tuple of random tapes. -/
noncomputable def repetitionErrors {Ω : Type} {n : Nat} (bad : Ω → Prop) (tapes : Fin n → Ω) : Nat :=
  ∑ i, indicator (bad (tapes i)) 1

/-- Accept a strict majority of the 2k runs. A tie is rejecting. -/
noncomputable def majorityAccept {Ω : Type} [Fintype Ω] (decideTape : Ω → Bool) (k : Nat) :
    Finset (Fin (2 * k) → Ω) := by
  classical
  exact Finset.univ.filter (fun tapes => k < repetitionErrors (fun t => decideTape t = true) tapes)

end NPOracle
