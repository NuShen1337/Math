import Theoretical.Hierarchy.Toda.TodaCountLiftModel
import Theoretical.Witness.ProbabilityModel

namespace NPOracle.TodaCountLift

/-- Each lift selects one of four cubic branches or three quartic branches.
All counts arise from accepting witness combinations with no cancellation. -/
def Witness (base : Type) : Nat → Type
  | 0 => base
  | t + 1 => (Fin 4 × (Fin 3 → Witness base t)) ⊕ (Fin 3 × (Fin 4 → Witness base t))

instance witnessFintype (base : Type) [Fintype base] (levels : Nat) : Fintype (Witness base levels) := by
  induction levels with
  | zero => exact inferInstanceAs (Fintype base)
  | succ levels ih =>
    letI := ih
    exact inferInstanceAs (Fintype ((Fin 4 × (Fin 3 → Witness base levels)) ⊕ (Fin 3 × (Fin 4 → Witness base levels))))

def check {base : Type} (verify : base → Bool) : (levels : Nat) → Witness base levels → Bool
  | 0, proof => verify proof
  | levels + 1, .inl (_, children) => (List.ofFn children).all (check verify levels)
  | levels + 1, .inr (_, children) => (List.ofFn children).all (check verify levels)

def outerCheck {Outer base : Type} (levels : Nat) (verify : Outer → base → Bool)
    (proof : Outer × Witness base levels) : Bool := check (verify proof.1) levels proof.2

/-- A fixed-width bit reservation, with three tag bits and four child
blocks, permits padding the unused cubic branch block canonically. -/
def reservedBits (leaf : Nat) : Nat → Nat
  | 0 => leaf
  | t + 1 => 3 + 4 * reservedBits leaf t

def usedBits {base : Type} (leafBits : base → Nat) : (levels : Nat) → Witness base levels → Nat
  | 0, proof => leafBits proof
  | levels + 1, .inl (_, children) => 3 + ∑ i, usedBits leafBits levels (children i)
  | levels + 1, .inr (_, children) => 3 + ∑ i, usedBits leafBits levels (children i)

end NPOracle.TodaCountLift
