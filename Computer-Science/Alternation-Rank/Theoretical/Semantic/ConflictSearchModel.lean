import Statement
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset

namespace NPOracle

namespace ConflictSearch

variable {D : Type} [DecidableEq D]

def Hits (chosen : Finset D) (constraints : Finset (Finset D)) : Prop :=
  ∀ c ∈ constraints, ∃ p ∈ c, p ∈ chosen

def Minimum (constraints : Finset (Finset D)) (chosen : Finset D) : Prop :=
  Hits chosen constraints ∧ ∀ a, Hits a constraints → chosen.card ≤ a.card

/-- Each unsuccessful call returns a genuinely new counterexample to the
minimum hitting set for the conflicts already known. -/
inductive Refines (all : Finset (Finset D)) :
    Finset (Finset D) → Finset D → Nat → Prop where
  | done {known chosen} : Minimum known chosen → Hits chosen all → Refines all known chosen 0
  | next {known trial c chosen steps} : Minimum known trial → c ∈ all → (¬ ∃ p ∈ c, p ∈ trial) →
      Refines all (insert c known) chosen steps → Refines all known chosen (steps + 1)

end ConflictSearch

namespace SemanticConflict

abbrev Label (n : Nat) := Σ i : Fin n, Fin i.val × Bool

def selectedGraph {n : Nat} (chosen : Finset (Label n)) : SignedDAG n where
  pos i j := ⟨i, (j, true)⟩ ∈ chosen
  neg i j := ⟨i, (j, false)⟩ ∈ chosen

noncomputable def clause {n : Nat} (i : Fin n) (p q : History i) : Finset (Label n) := by
  classical
  exact (Finset.univ : Finset (Fin i.val)).biUnion fun j =>
    if p j = q j then ∅ else {⟨i, (j, p j)⟩}

noncomputable def constraints {n : Nat} (F : System n) : Finset (Finset (Label n)) := by
  classical
  exact Finset.univ.powerset.filter fun c =>
    ∃ (i : Fin n) (x y : Transcript n),
      CertifiedBefore F x i.val ∧ CertifiedBefore F y i.val ∧
      F i (history x i) ∧ ¬ F i (history y i) ∧ c = clause i (history x i) (history y i)

end SemanticConflict

end NPOracle
