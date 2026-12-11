import Theoretical.Hierarchy.Field.CertifiedCoordinateCheckerModel
import Theoretical.Hierarchy.Advice.CertifiedOracleChecker
import Theoretical.Hierarchy.Field.CompiledCoordinateChecker

open scoped BigOperators Polynomial

namespace NPOracle.OracleDecision

theorem eval_and_then {Q A B : Type} (answer : Q → Bool) (next : A → OracleDecision Q B)
    (tree : OracleDecision Q A) : (andThen next tree).eval answer = (next (tree.eval answer)).eval answer := by
  induction tree with
  | result a => rfl
  | ask q k ih => exact ih (answer q)

theorem eval_collect {Q A : Type} (answer : Q → Bool) (n : Nat) (queries : Fin n → OracleDecision Q A) :
    (collect n queries).eval answer = fun i => (queries i).eval answer := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih =>
    simp only [collect, eval_and_then, eval, ih]
    exact funext (Fin.cases rfl (fun _ => rfl))

theorem trace_and_then {Q A B : Type} (answer : Q → Bool) (next : A → OracleDecision Q B)
    (tree : OracleDecision Q A) :
    (andThen next tree).trace answer = tree.trace answer ++ (next (tree.eval answer)).trace answer := by
  induction tree with
  | result a => rfl
  | ask q k ih =>
    simp only [andThen, trace, eval, List.cons_append, ih]

end NPOracle.OracleDecision

namespace NPOracle.LocalArithmetization.CoordinateCircuit

open OracleDecision

variable {F W : Type} [Field F] [DecidableEq F] [Module (ZMod 2) F] {h : Nat}

/-- Evaluating the decision tree with a total oracle reproduces the same
interpolation message as the parity circuit oracle interface. -/
theorem message_decision_eval (field : List F) (code : F ≃ (Fin h → Bool))
    (basis : Module.Basis (Fin h) (ZMod 2) F) (coords : Fin h → F →+ ZMod 2) (cs : List Constraint)
    (nodes : Fin (degreeBound cs + 1) → F) (answer : CircuitQuery → Bool)
    (history : List F) (r : Nat) :
    (messageDecision field code basis coords cs nodes history r).eval answer =
      sampleInterpolation nodes (fun j => ∑ i, (bit (R := ZMod 2)
        (circuitQueryBit field code coords cs (fun n C => answer ⟨n, C⟩) history r (nodes j) i)) • basis i) := by
  simp [messageDecision, eval_and_then, eval_collect, eval, circuitQueryBit]

/-- The explicit adaptive tree runs exactly the compiled program checker. -/
theorem checker_decision_eval (field : List F) (code : F ≃ (Fin h → Bool))
    (basis : Module.Basis (Fin h) (ZMod 2) F) (coords : Fin h → F →+ ZMod 2) (cs : List Constraint)
    (nodes : Fin (degreeBound cs + 1) → F) (answer : CircuitQuery → Bool)
    (history : List F) (r : Nat) (tape : Fin r → F) (claim : F) :
    (checkerDecision field code basis coords cs nodes history tape claim).eval answer =
      SumCheck.passes (traceValue cs)
        (coordinateProver basis nodes (circuitQueryBit field code coords cs (fun n C => answer ⟨n, C⟩))
          (history.length + r)) (degreeBound cs) history tape claim := by
  induction r generalizing history claim with
  | zero => rfl
  | succ r ih =>
    have hrem : history.length + (r + 1) - (history.length + 1) = r := by omega
    let candidate (n : Nat) (C : BooleanCircuit n) := answer ⟨n, C⟩
    let prover := coordinateProver basis nodes (circuitQueryBit field code coords cs candidate)
    let g := prover (history.length + (r + 1)) history
    have hmessage : (messageDecision field code basis coords cs nodes history r).eval answer = g := by
      rw [message_decision_eval]
      simp [g, prover, coordinateProver, hrem, candidate]
    have hlength : (history ++ [tape 0]).length + r = history.length + (r + 1) := by simp; omega
    rw [checkerDecision, eval_and_then, hmessage, SumCheck.passes]
    rcases htest : decide (g.natDegree ≤ degreeBound cs) && decide (g.eval 0 + g.eval 1 = claim) with _ | _
    · have hfail : ¬ (g.natDegree ≤ degreeBound cs ∧ g.eval 0 + g.eval 1 = claim) := by
        intro hok
        simp [hok.1, hok.2] at htest
      rw [ite_eq_right hfail]
      rfl
    · have hok : g.natDegree ≤ degreeBound cs ∧ g.eval 0 + g.eval 1 = claim := by
        simpa using htest
      rw [ite_eq_left hok, Bool.true_and, ih, hlength]

/-- Correct advice supplies a checked accepting transcript on every tape. -/
theorem certified_coordinate_checker_complete (field : List F) (hfield : ∀ x, x ∈ field)
    (code : F ≃ (Fin h → Bool)) (basis : Module.Basis (Fin h) (ZMod 2) F)
    (coords : Fin h → F →+ ZMod 2) (hcoords : ∀ i, coords i = (basis.coord i).toAddMonoidHom)
    (cs : List Constraint) (nodes : Fin (degreeBound cs + 1) → F) (hnodes : Function.Injective nodes)
    (verify : CircuitQuery → Bool → W → Bool) (answer : CircuitQuery → Bool)
    (hgood : ∀ q, ∃ w, verify q (answer q) w = true)
    (honest : ∀ n (C : BooleanCircuit n), answer ⟨n, C⟩ =
      (((∑ v : Fin n → Bool, indicator (C.eval v = true) 1) % 2) == 1))
    (history : List F) {r : Nat} (tape : Fin r → F) :
    CertifiedOutput verify (checkerDecision field code basis coords cs nodes history tape
      (SumCheck.partialSum (traceValue cs) history r)) true := by
  let tree := checkerDecision field code basis coords cs nodes history tape
    (SumCheck.partialSum (traceValue cs) history r)
  have he : tree.eval answer = true := (checker_decision_eval field code basis coords cs nodes answer
    history r tape _).trans (compiled_checker_complete field hfield code basis coords hcoords cs nodes hnodes
      (fun n C => answer ⟨n, C⟩) honest history r tape)
  simpa only [he] using certify_actual_path verify answer tree (fun q _ => hgood q)

/-- Missing or invalid advice transcripts cannot increase the error of the
compiled parity program checker on a wrong initial field claim. -/
theorem certified_coordinate_checker_sound [Fintype F]
    (field : List F) (code : F ≃ (Fin h → Bool)) (basis : Module.Basis (Fin h) (ZMod 2) F)
    (coords : Fin h → F →+ ZMod 2) (cs : List Constraint) (nodes : Fin (degreeBound cs + 1) → F)
    (verify : CircuitQuery → Bool → W → Bool) (hstrong : NoConflictingAnswers verify)
    (history : List F) (r : Nat) (claim : F) (hwrong : claim ≠ SumCheck.partialSum (traceValue cs) history r) :
    (eventCount (Fin r → F) (fun tape => CertifiedOutput verify
      (checkerDecision field code basis coords cs nodes history tape claim) true) : ℝ) /
        Fintype.card (Fin r → F) ≤ (r : ℝ) * degreeBound cs / Fintype.card F := by
  have hle := eventCount_mono (α := Fin r → F) (P := fun tape => CertifiedOutput verify
    (checkerDecision field code basis coords cs nodes history tape claim) true)
    (fun tape hcert => certified_output_agrees verify hstrong
      (checkerDecision field code basis coords cs nodes history tape claim) hcert)
  have hsound := compiled_checker_sound field code basis coords cs nodes
    (fun n C => completedAnswer verify ⟨n, C⟩) history r claim hwrong
  simp_rw [checker_decision_eval] at hle
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)).trans
  rw [← uniformPrior_event]
  classical
  convert hsound using 2 with tape
  simp [indicator]

end NPOracle.LocalArithmetization.CoordinateCircuit
