import Theoretical.Witness.ProbabilityModel
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Sum

namespace NPOracle

namespace FairSampling

/-- One acceptance block consists of equal-probability labels. Right labels
consume a block without producing an output. -/
abbrev Tape (d reject blocks : Nat) := Fin blocks → Fin d ⊕ Fin reject

def first {d reject : Nat} : {blocks : Nat} → Tape d reject blocks → Option (Fin d)
  | 0, _ => none
  | _blocks + 1, t =>
    match t 0 with
    | .inl a => some a
    | .inr _ => first (Fin.tail t)

end FairSampling

end NPOracle
