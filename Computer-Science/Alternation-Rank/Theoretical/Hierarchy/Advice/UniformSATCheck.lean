import Theoretical.Hierarchy.Advice.BatchReplayPorts
import Theoretical.Hierarchy.Toda.TodaSATPorts
import Theoretical.Machines.BitOracle.BitDigits
import Theoretical.Hierarchy.Advice.RawParityAdviceModel

namespace NPOracle.TodaExistential.Timed.SATPorts

open BitEmit RawSATBatch SATQueryCertificate BinaryResidue

private theorem truncate {k : Nat} (w : List Bool) (le : w.length ≤ k) (x : Transcript k) :
    (paddedCircuit w.length w).eval (padCoinPrefix le x) = (paddedCircuit k w).eval x := by
  cases h : read w with
  | none => simp [paddedCircuit,h]
  | some q =>
    have m : q.width ≤ w.length := by
      rw [read_exact h,encode,List.length_append,ThresholdEncoding.unary_length]
      omega
    simp only [paddedCircuit,h,dite_eq_left m,dite_eq_left (m.trans le),
      BooleanCircuit.eval_ofFormula,UnboundedFormula.rename_inputs_eval]
    rfl

theorem padded_writer {A : Type} {s w : A → List Bool} {k : A → Nat}
    (hw : Writes s w) (x : ∀ a, Transcript (k a)) (hx : Writes s (fun a => List.ofFn (x a)))
    (le : ∀ a, (w a).length ≤ k a) :
    Tests s (fun a => (paddedCircuit (k a) (w a)).eval (x a)) := by
  let m := fun a => (w a).length
  let v := fun a => padCoinPrefix (le a) (x a)
  have pad : Writes s (fun a => List.ofFn (v a)) := by
    apply Writes.digits hw.length
    exact Tests.digit (f := fun z : Rows m => x z.1) (hx.row m)
      (fun z => z.2.castLE (le z.1)) (Counts.column s m)
  refine Ports.test_writer verifier clock hw pad (Writes.fixed _ []) (Writes.fixed _ []) fun a => ?_
  rw [← truncate _ (le a)]
  exact evaluate _ _

end NPOracle.TodaExistential.Timed.SATPorts
