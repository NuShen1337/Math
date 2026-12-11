import Theoretical.Witness.ProbabilityModel

namespace NPOracle

namespace BatchAdvice

def truthful {t q : Nat} (actual claim : Fin t → Fin q → Bool) : Prop :=
  ∀ i j, claim i j = true → actual i j = true

noncomputable def yesCount {t q : Nat} (answers : Fin t → Fin q → Bool) : Nat :=
  eventCount (Fin t × Fin q) (fun p => answers p.1 p.2 = true)

noncomputable def correctCount {t q : Nat} (out : Fin t → (Fin q → Bool) → Bool)
    (answers : Fin t → Fin q → Bool) (label : Bool) : Nat :=
  eventCount (Fin t) (fun i => out i (answers i) = label)

end BatchAdvice

end NPOracle
