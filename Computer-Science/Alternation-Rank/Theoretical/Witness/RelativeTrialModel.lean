import Theoretical.Witness.RelativeRunModel
import Theoretical.Witness.OrderedLayerModel
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace NPOracle.OracleDiagonal.Relative

/-- Configuration type and code are fixed across all input lengths.
The diagonal argument permits the entire code to vary with the index. -/
structure Trial where
  C : Type
  step : C → Action C
  clock : Polynomial Nat
  coins : Polynomial Nat
  start : Word → Word → C

namespace Trial

variable (A : Trial) (q : Nat)

abbrev Tape := Transcript (A.coins.eval q)

noncomputable def output (O : Oracle) (x : Word) (t : A.Tape x.length) :=
  run A.step (A.clock.eval x.length) O (A.clock.eval x.length) 1 (A.start x (List.ofFn t))

noncomputable def success (O : Oracle) : ℝ :=
  let s := A.clock.eval q
  ∑ t : A.Tape q, uniformPrior _ t *
    (indicator (run A.step s O s 1 (A.start (List.replicate q true) (List.ofFn t)) =
      orderedLayerLabel q O) 1 : Nat)

end Trial

end NPOracle.OracleDiagonal.Relative
