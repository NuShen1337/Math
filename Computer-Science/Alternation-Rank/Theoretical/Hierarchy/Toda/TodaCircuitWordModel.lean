import Theoretical.Hierarchy.Toda.TodaWordModel
import Theoretical.Hierarchy.Advice.ParityBatchOneQueryModel

namespace NPOracle.TodaExistential.Word

open Quantifiers ParityBatchOneQuery

/-- A final existential block records one bit per gate of the matrix circuit. -/
def extend (g : Nat) : Quantifiers → Quantifiers
  | .done => .existsBits g .done
  | .existsBits n rest => .existsBits n (extend g rest)
  | .forallBits n rest => .forallBits n (extend g rest)

def earlier (g : Nat) : (qs : Quantifiers) → Inputs qs → Inputs (extend g qs)
  | .done, i => i.elim
  | .existsBits _ _, .inl i | .forallBits _ _, .inl i => .inl i
  | .existsBits _ rest, .inr i | .forallBits _ rest, .inr i => .inr (earlier g rest i)

def later (g : Nat) : (qs : Quantifiers) → Fin g → Inputs (extend g qs)
  | .done, i => .inl i
  | .existsBits _ rest, i | .forallBits _ rest, i => .inr (later g rest i)

def complete (g : Nat) : (qs : Quantifiers) → Assignments qs → Transcript g → Assignments (extend g qs)
  | .done, _, t => (t, ())
  | .existsBits _ rest, (x, a), t | .forallBits _ rest, (x, a), t => (x, complete g rest a t)

def flat (qs : Quantifiers) (a : Assignments qs) : Transcript (order qs).width :=
  valuation qs a ∘ (order qs).index.symm

def traceWire (qs : Quantifiers) (g : Nat) (i : Fin ((order qs).width + g)) : Fin (order (extend g qs)).width :=
  (order (extend g qs)).index
    (Sum.elim (earlier g qs ∘ (order qs).index.symm) (later g qs) (finSumFinEquiv.symm i))

def fromCircuit (qs : Quantifiers) (C : BooleanCircuit (order qs).width) : Instance :=
  ⟨extend C.gateCount qs, (validTraceFormula C).renameInputs (traceWire qs C.gateCount)⟩

end NPOracle.TodaExistential.Word
