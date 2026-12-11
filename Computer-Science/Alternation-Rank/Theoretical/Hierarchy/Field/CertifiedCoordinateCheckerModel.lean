import Theoretical.Hierarchy.Advice.CertifiedOracleCheckerModel
import Theoretical.Hierarchy.Field.CompiledCoordinateCheckerModel

open scoped BigOperators Polynomial

namespace NPOracle.OracleDecision

def andThen {Q A B : Type} (next : A → OracleDecision Q B) : OracleDecision Q A → OracleDecision Q B
  | .result a => next a
  | .ask q k => .ask q (fun b => andThen next (k b))

/-- Run one finite family of computations in index order and retain all outcomes. -/
def collect {Q A : Type} : (n : Nat) → (Fin n → OracleDecision Q A) → OracleDecision Q (Fin n → A)
  | 0, _ => .result Fin.elim0
  | n + 1, queries => andThen (fun a => andThen (fun rest => .result (Fin.cons a rest))
      (collect n (fun i => queries i.succ))) (queries 0)

end NPOracle.OracleDecision

namespace NPOracle.LocalArithmetization.CoordinateCircuit

abbrev CircuitQuery := Σ n, BooleanCircuit n

variable {F : Type} [Field F] [DecidableEq F] {h : Nat}

/-- The interpolation message as an actual sequence of circuit oracle queries. -/
noncomputable def messageDecision [Module (ZMod 2) F] (field : List F)
    (code : F ≃ (Fin h → Bool)) (basis : Module.Basis (Fin h) (ZMod 2) F)
    (coords : Fin h → F →+ ZMod 2) (cs : List Constraint) (nodes : Fin (degreeBound cs + 1) → F)
    (history : List F) (remaining : Nat) : OracleDecision CircuitQuery F[X] :=
  .andThen (fun all => .result (sampleInterpolation nodes fun j =>
    ∑ i, (bit (R := ZMod 2) (all j i)) • basis i)) <|
  .collect (degreeBound cs + 1) (fun j => OracleDecision.collect h fun i =>
    .ask ⟨_, compiledCircuit remaining field code (coords i) cs (history ++ [nodes j])⟩ .result)

/-- The sum-check verification with the random tape fixed and oracle queries
explicit. At each step the next batch of queries reads the revealed history. -/
noncomputable def checkerDecision [Module (ZMod 2) F] (field : List F)
    (code : F ≃ (Fin h → Bool)) (basis : Module.Basis (Fin h) (ZMod 2) F)
    (coords : Fin h → F →+ ZMod 2) (cs : List Constraint) (nodes : Fin (degreeBound cs + 1) → F) :
    (history : List F) → {r : Nat} → (Fin r → F) → F → OracleDecision CircuitQuery Bool
  | history, 0, _, claim => .result (decide (claim = traceValue cs history))
  | history, r + 1, tape, claim => .andThen (fun g =>
      if g.natDegree ≤ degreeBound cs ∧ g.eval 0 + g.eval 1 = claim then
        checkerDecision field code basis coords cs nodes (history ++ [tape 0])
          (fun i : Fin r => tape i.succ) (g.eval (tape 0))
      else .result false)
      (messageDecision field code basis coords cs nodes history r)

end NPOracle.LocalArithmetization.CoordinateCircuit
