import Theoretical.Witness.ProbabilityModel

namespace NPOracle.TodaVote

/-- A trial contains one extra flag, a witness and a block of free bits.
The all-zero tail after a set flag is the sole extra rejecting trial. -/
abbrev Trial (m b : Nat) := Bool × Transcript m × Transcript (b+1)

def valid {m b : Nat} (a : Trial m b) : Prop :=
  a.1 = false ∨ (a.2.1 = (fun _ => false) ∧ a.2.2 = (fun _ => false))

def hit {m b : Nat} (V : Transcript m → Bool) (a : Trial m b) : Bool :=
  !a.1 && V a.2.1 && decide (a.2.2 = fun _ => false)

abbrev Samples (m b : Nat) := Fin (2*b+1) → Trial m b

def accept {m b : Nat} (V : Transcript m → Bool) (x : Samples m b) : Prop :=
  (∀ i, valid (x i)) ∧ b+1 ≤ ∑ i, (hit V (x i)).toNat

noncomputable def votes {m b : Nat} (V : Transcript b → Transcript m → Bool) :=
  eventCount (Transcript b × Samples m b) (fun x => accept (V x.1) x.2)

end NPOracle.TodaVote
