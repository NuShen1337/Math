import Theoretical.Hierarchy.Field.CompiledCoordinateCheckerModel
import Theoretical.Hierarchy.Field.CoordinateCircuitCompiler

open scoped BigOperators

namespace NPOracle.LocalArithmetization.CoordinateCircuit

variable {F : Type} [Field F] [DecidableEq F] {h : Nat}

/-- A parity oracle for Boolean circuits returns the requested binary
coordinate of the actual sum-check partial sum. -/
theorem compiled_coordinate_query_correct (field : List F) (hfield : ∀ x, x ∈ field)
    (code : F ≃ (Fin h → Bool)) (coord : F →+ ZMod 2) (cs : List Constraint)
    (history : List F) (w : Nat) :
    coord (SumCheck.partialSum (traceValue cs) history w) =
      bit (((∑ v : Wire w cs.length h → Bool,
        indicator ((compiledCircuit w field code coord cs history).eval v = true) 1) % 2) == 1) := by
  rw [compiled_coordinate_accepting_count field hfield, coordinate_tail_is_parity]

/-- Honest answers to the compiled Boolean circuits suffice for complete
sum-check verification of the initial claim. -/
theorem compiled_checker_complete [Module (ZMod 2) F] (field : List F)
    (hfield : ∀ x, x ∈ field) (code : F ≃ (Fin h → Bool))
    (basis : Module.Basis (Fin h) (ZMod 2) F) (coords : Fin h → F →+ ZMod 2)
    (hcoords : ∀ i, coords i = (basis.coord i).toAddMonoidHom) (cs : List Constraint)
    (nodes : Fin (degreeBound cs + 1) → F) (hnodes : Function.Injective nodes)
    (candidate : ParityCircuitOracle)
    (honest : ∀ n (C : BooleanCircuit n), candidate n C =
      (((∑ v : Fin n → Bool, indicator (C.eval v = true) 1) % 2) == 1))
    (history : List F) (r : Nat) (tape : Fin r → F) :
    SumCheck.passes (traceValue cs)
      (coordinateProver basis nodes (circuitQueryBit field code coords cs candidate) (history.length + r))
      (degreeBound cs) history tape (SumCheck.partialSum (traceValue cs) history r) = true := by
  apply coordinate_checker_complete cs basis nodes hnodes
  intro past remaining z i
  rw [circuitQueryBit, honest, compiled_coordinate_accepting_count field hfield, hcoords]

/-- For an incorrect initial value, even an arbitrary Boolean-circuit
parity oracle passes with probability at most the usual sum-check bound. -/
theorem compiled_checker_sound [Fintype F] [Module (ZMod 2) F]
    (field : List F) (code : F ≃ (Fin h → Bool))
    (basis : Module.Basis (Fin h) (ZMod 2) F) (coords : Fin h → F →+ ZMod 2) (cs : List Constraint)
    (nodes : Fin (degreeBound cs + 1) → F) (candidate : ParityCircuitOracle)
    (history : List F) (r : Nat) (claim : F)
    (hwrong : claim ≠ SumCheck.partialSum (traceValue cs) history r) :
    (∑ tape : Fin r → F, uniformPrior _ tape *
      ((indicator (SumCheck.passes (traceValue cs)
        (coordinateProver basis nodes (circuitQueryBit field code coords cs candidate) (history.length + r))
        (degreeBound cs) history tape claim = true) 1 : Nat) : ℝ)) ≤ (r : ℝ) * degreeBound cs / Fintype.card F :=
  coordinate_checker_sound cs basis nodes _ history r claim hwrong

/-- The size bound counts formula nodes in the actual circuit sent to
the parity oracle. -/
theorem compiled_coordinate_circuit_size (field : List F) (hfield : 0 < field.length)
    (code : F ≃ (Fin h → Bool)) (coord : F →+ ZMod 2) (cs : List Constraint)
    (hlocal : ∀ c ∈ cs, c.arity ≤ 3) (history : List F) (w : Nat) :
    (compiledCircuit w field code coord cs history).formulaNodes ≤
      5 + 2 * h + cs.length * (1 + field.length ^ 4 * (11 + 4 * h)) + field.length * (1 + 2 * h) := by
  simpa [compiledCircuit, BooleanCircuit.formulaNodes, BooleanCircuit.ofFormula, List.finRange_succ] using
    compiled_coordinate_formula_size field hfield code coord cs hlocal history w

end NPOracle.LocalArithmetization.CoordinateCircuit
