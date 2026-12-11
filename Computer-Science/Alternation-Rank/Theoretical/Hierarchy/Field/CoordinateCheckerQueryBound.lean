import Theoretical.Hierarchy.Field.CertifiedCoordinateChecker

namespace NPOracle.OracleDecision

private theorem trace_collect_length {Q A : Type} (answer : Q → Bool) (n : Nat)
    (queries : Fin n → OracleDecision Q A) (budget : Nat)
    (hbudget : ∀ i, ((queries i).trace answer).length = budget) :
    ((collect n queries).trace answer).length = n * budget := by
  induction n with
  | zero => simp [collect, trace]
  | succ n ih =>
    simp [collect, trace_and_then, trace, hbudget, ih (fun i => queries i.succ) (fun i => hbudget i.succ),
      Nat.succ_mul, Nat.add_comm]

end NPOracle.OracleDecision

namespace NPOracle.LocalArithmetization.CoordinateCircuit

open OracleDecision

variable {F : Type} [Field F] [DecidableEq F] [Module (ZMod 2) F] {h : Nat}

/-- One checked message uses exactly one oracle query per interpolation
point and binary coordinate. -/
theorem message_decision_query_count (field : List F) (code : F ≃ (Fin h → Bool))
    (basis : Module.Basis (Fin h) (ZMod 2) F) (coords : Fin h → F →+ ZMod 2) (cs : List Constraint)
    (nodes : Fin (degreeBound cs + 1) → F) (answer : CircuitQuery → Bool)
    (history : List F) (r : Nat) :
    ((messageDecision field code basis coords cs nodes history r).trace answer).length =
      (degreeBound cs + 1) * h := by
  simp only [messageDecision, trace_and_then, trace, List.append_nil]
  apply trace_collect_length
  intro j
  let query (i : Fin h) : OracleDecision CircuitQuery Bool :=
    .ask ⟨_, compiledCircuit r field code (coords i) cs (history ++ [nodes j])⟩ .result
  exact (trace_collect_length answer h query 1 (fun _ => rfl)).trans (Nat.mul_one h)

/-- The whole adaptive checker uses at most the product of the number of
remaining rounds, interpolation points, and binary coordinates. -/
theorem checker_decision_query_bound (field : List F) (code : F ≃ (Fin h → Bool))
    (basis : Module.Basis (Fin h) (ZMod 2) F) (coords : Fin h → F →+ ZMod 2) (cs : List Constraint)
    (nodes : Fin (degreeBound cs + 1) → F) (answer : CircuitQuery → Bool)
    (history : List F) (r : Nat) (tape : Fin r → F) (claim : F) :
    ((checkerDecision field code basis coords cs nodes history tape claim).trace answer).length ≤
      r * ((degreeBound cs + 1) * h) := by
  induction r generalizing history claim with
  | zero => simp [checkerDecision, trace]
  | succ r ih =>
    rw [checkerDecision, trace_and_then, List.length_append, message_decision_query_count]
    split
    · calc
        _ ≤ ((degreeBound cs + 1) * h) + r * ((degreeBound cs + 1) * h) :=
          Nat.add_le_add_left (ih _ _ _) _
        _ = _ := (Nat.add_comm _ _).trans (Nat.succ_mul r _).symm
    · simp [trace, Nat.succ_mul]

end NPOracle.LocalArithmetization.CoordinateCircuit
