import Theoretical.Hierarchy.Toda.TodaHierarchyModel
import Theoretical.Hierarchy.Toda.TodaCountCircuitModel
import Theoretical.Machines.SAT.SATQueryCertificateModel

namespace NPOracle.TodaExistential.Timed

open Polynomial ParityBatchOneQuery

/-- The same polynomially clocked witness relation gives an NP language
and a counting function. The clock is a bound on every witness. -/
structure WitnessProblem where
  verifier : Verifier
  clock : Polynomial Nat
  witness : Polynomial Nat

namespace WitnessProblem

variable (P : WitnessProblem)

def description : Description := ⟨.existsBits P.witness .done, P.verifier, P.clock⟩

def Accepts (w : List Bool) (x : Transcript (P.witness.eval w.length)) :=
  P.verifier.Runs (P.clock.eval w.length) (fixedInput w) x true

def Total : Prop := ∀ (w : List Bool) (x : Transcript (P.witness.eval w.length)), ∃ b,
  P.verifier.Runs (P.clock.eval w.length) (fixedInput w) x b

def language (w : List Bool) : Prop := ∃ x, P.Accepts w x

noncomputable def count (w : List Bool) : Nat := eventCount _ (P.Accepts w)

def predicate (w : List Bool) : BooleanCircuit (P.witness.eval w.length) :=
  P.verifier.circuit (fixedInput w) (P.witness.eval w.length) (P.clock.eval w.length)

def formula (w : List Bool) : SATQueryCertificate.Query :=
  ⟨P.witness.eval w.length + (P.predicate w).gateCount, validTraceFormula (P.predicate w)⟩

def satWord (w : List Bool) : List Bool :=
  SATQueryCertificate.encode (P.formula w)

def countWord (w : List Bool) : List Bool :=
  BinaryResidue.encodeParityCircuit ⟨(P.formula w).width, BooleanCircuit.ofFormula (P.formula w).formula⟩

noncomputable def lengthBound : Polynomial Nat :=
  let g := P.description.gates
  let n := P.witness + g
  2 * n + 4 + (5 + n) * (3 + 7 * g + 2 * (g * C P.verifier.gateMax))

end WitnessProblem

def InNP (L : List Bool → Prop) : Prop :=
  ∃ P : WitnessProblem, P.Total ∧ P.language = L

def InSharpP (f : List Bool → Nat) : Prop :=
  ∃ P : WitnessProblem, P.Total ∧ P.count = f

end NPOracle.TodaExistential.Timed
