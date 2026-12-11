import Theoretical.Witness.LayerQueryModel
import Theoretical.Witness.WitnessBatchesModel

namespace NPOracle.OracleDiagonal.Relative

/-- One outer transition. The continuation sees the complete vector
of answers at once. Direct membership has its own instruction. -/
inductive Action (C : Type) where
  | halt (b : Bool)
  | next (c : C)
  | direct (w : Word) (k : Bool → C)
  | send (qs : List LayerQuery) (k : Word → C)

variable {C : Type}

/-- A single clock bounds the number of questions per batch, the
length of each base address, and each verifier's branch time. -/
def Allowed (s : Nat) (qs : List LayerQuery) : Prop :=
  qs.length ≤ s ∧ ∀ u ∈ qs, u.clock ≤ s ∧ u.budget ≤ s

noncomputable def run (step : C → Action C) (s : Nat) (O : Oracle) :
    Nat → Nat → C → Bool
  | 0, _, _ => false
  | t+1, r, c =>
    match step c with
    | .halt b => b
    | .next d => run step s O t r d
    | .direct w k => if w.length ≤ s then run step s O t r (k (O w)) else false
    | .send qs k =>
      match r with
      | 0 => false
      | r+1 => @ite _ (Allowed s qs) (Classical.propDecidable _)
          (run step s O t r (k (qs.map (LayerQuery.answer O)))) false

variable (q : Nat) (bg : Oracle)

abbrev Marks (q : Nat) := Witnesses (2^q-1) (2^(4*q))
abbrev Active (q : Nat) := Fin (2^q-1) → Prop
abbrev Question (q : Nat) := WitnessQuestion (2^q-1) (2^(4*q))
abbrev Plan (q r m : Nat) := WitnessBatchPlan (2^q-1) (2^(4*q)) r m

noncomputable def patched (a : Active q) (z : Marks q) :=
  install q bg (witnessPayload q a z)

def Fits (r m cost : Nat) (f : Oracle → Bool) :=
  ∃ P : Plan q r m, ∀ (a : Active q) (z : Marks q),
    P.tree.eval (fun u => u.answer a z) = f (patched q bg a z) ∧
    ((P.tree.trace (fun u => u.answer a z)).map WitnessQuestion.cost).sum ≤ cost

end NPOracle.OracleDiagonal.Relative
