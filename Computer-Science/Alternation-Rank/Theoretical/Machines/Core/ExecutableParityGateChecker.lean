import Theoretical.Machines.Core.ExecutableParityGateCheckerModel
import Theoretical.Hierarchy.Field.ConstructedResidueChecker
import Theoretical.Hierarchy.Field.GateArithmetization
import Mathlib.Algebra.CharP.Algebra

open scoped BigOperators

namespace NPOracle.BinaryResidue

open BinaryIrreducible LocalArithmetization LocalArithmetization.CoordinateCircuit BinarySumCheckField

private theorem accepting_parity_gate {F : Type} [Field F] [CharP F 2] {w : Nat} (C : GateCircuit (0 + w)) :
    SumCheck.partialSum (traceValue C.constraints) ([] : List F) (gateCheckerRounds C) = bit (circuitParity C.toCircuit) := by
  classical
  have hgate := GateCircuit.circuit_accepting_parity (F := F) (n := 0) C Fin.elim0
  simp only [List.ofFn_zero, List.map_nil, gateCheckerRounds] at hgate ⊢
  rw [hgate, circuitParity]
  have hsplit : (∑ v : Fin (0 + w) → Bool, indicator (C.toCircuit.eval v = true) 1) =
      ∑ y : Fin w → Bool, bit (C.toCircuit.eval (Fin.append Fin.elim0 y)) := by
    let e := Fin.appendEquiv (α := Bool) 0 w
    rw [← Equiv.sum_comp e (fun v => indicator (C.toCircuit.eval v = true) 1), Fintype.sum_prod_type]
    have : Unique (Fin 0 → Bool) := ⟨⟨Fin.elim0⟩, fun _ => funext fun i => Fin.elim0 i⟩
    rw [Fintype.sum_unique]
    apply Finset.sum_congr rfl
    intro v _
    have he : (default : Fin 0 → Bool) = Fin.elim0 := Subsingleton.elim _ _
    change indicator (C.toCircuit.eval (Fin.append default v) = true) 1 = _
    rw [he]
    cases C.toCircuit.eval (Fin.append Fin.elim0 v) <;> simp [bit, indicator]
  rw [hsplit]

private theorem quotient_gate_claim {w : Nat} (C : GateCircuit (0 + w)) (candidate : ParityCircuitOracle)
    (modulus : Coefficients (width (gateCheckerRounds C) (degreeBound C.constraints))) :
    quotientValue modulus (gateCheckerClaim C candidate) = bit (candidate (0 + w) C.toCircuit) := by
  cases h : candidate (0 + w) C.toCircuit with
  | false => simp [gateCheckerClaim, h, bit, quotient_zero]
  | true => simp [gateCheckerClaim, h, bit, quotient_one (width_pos _ _)]

/-- The executable circuit checker accepts on every tape when the
candidate computes the parity language everywhere. -/
theorem check_parity_gate_complete {w : Nat} (C : GateCircuit (0 + w)) (candidate : ParityCircuitOracle)
    (honest : ∀ n (Q : BooleanCircuit n), candidate n Q = circuitParity Q) (tape : GateCheckerTape C) :
    checkParityGateCircuit C candidate tape = true := by
  obtain ⟨modulus, hmod, hirr, _, _⟩ := checker_modulus_and_nodes (gateCheckerRounds C) (degreeBound C.constraints)
  let : Fact (Irreducible (monicCandidate _ modulus)) := ⟨hirr⟩
  let : CharP (Residue modulus) 2 := ((AdjoinRoot.of (monicCandidate _ modulus)).charP_iff_charP 2).mp inferInstance
  have hclaim : quotientValue modulus (gateCheckerClaim C candidate) =
      SumCheck.partialSum (traceValue C.constraints) (([] : List (Coefficients _)).map (quotientValue modulus))
        (gateCheckerRounds C) := by
    rw [List.map_nil, accepting_parity_gate C, quotient_gate_claim, honest]
  rw [checkParityGateCircuit, run_constructed_checker_complete C.constraints (gateCheckerRounds C) candidate honest
    modulus hmod [] tape (gateCheckerClaim C candidate) hclaim]
  rfl

/-- If the candidate gives the wrong parity on the input circuit, the
executable checker accepts on at most one fourth of its encoded tapes. -/
theorem check_parity_gate_sound {w : Nat} (C : GateCircuit (0 + w)) (candidate : ParityCircuitOracle)
    (herror : candidate (0 + w) C.toCircuit ≠ circuitParity C.toCircuit) :
    (∑ tape : GateCheckerTape C, uniformPrior _ tape * ((indicator (checkParityGateCircuit C candidate tape = true) 1 : Nat) : ℝ)) ≤
      1 / 4 := by
  classical
  obtain ⟨modulus, hmod, hirr, _, _⟩ := checker_modulus_and_nodes (gateCheckerRounds C) (degreeBound C.constraints)
  let : Fact (Irreducible (monicCandidate _ modulus)) := ⟨hirr⟩
  let : CharP (Residue modulus) 2 := ((AdjoinRoot.of (monicCandidate _ modulus)).charP_iff_charP 2).mp inferInstance
  have hclaim : quotientValue modulus (gateCheckerClaim C candidate) ≠
      SumCheck.partialSum (traceValue C.constraints) (([] : List (Coefficients _)).map (quotientValue modulus))
        (gateCheckerRounds C) := by
    rw [List.map_nil, accepting_parity_gate C, quotient_gate_claim]
    intro he
    have hbit : Function.Injective (bit (R := Residue modulus)) := by
      intro a b h
      cases a <;> cases b <;> simp_all [bit]
    exact herror (hbit he)
  have hresult (tape : GateCheckerTape C) : checkParityGateCircuit C candidate tape = true ↔
      runConstructedChecker C.constraints (gateCheckerRounds C) candidate [] tape (gateCheckerClaim C candidate) = some true := by
    unfold checkParityGateCircuit
    cases runConstructedChecker C.constraints (gateCheckerRounds C) candidate [] tape (gateCheckerClaim C candidate) <;> simp
  simp_rw [hresult]
  exact run_constructed_checker_sound C.constraints (gateCheckerRounds C) candidate modulus hmod [] (gateCheckerClaim C candidate) hclaim

end NPOracle.BinaryResidue
