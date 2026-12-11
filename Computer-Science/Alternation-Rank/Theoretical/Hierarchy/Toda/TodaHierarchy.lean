import Theoretical.Hierarchy.Toda.TodaHierarchyModel
import Theoretical.Hierarchy.Toda.TodaClock
import Theoretical.Hierarchy.Toda.TodaCircuitWord
import Theoretical.Machines.SAT.RawSATBatch

namespace NPOracle.TodaExistential.Timed

open Polynomial Quantifiers BinaryResidue BitOracleTime

namespace Blocks

variable (B : Blocks) (n : Nat)

theorem depth_eq : depth (B.instantiate n) = B.count := by
  induction B <;> simp_all [instantiate, depth, count]

theorem input_eq : (Word.order (B.instantiate n)).width = B.inputSize.eval n := by
  induction B with
  | done => exact (eval_zero).symm
  | existsBits p tail ih | forallBits p tail ih =>
    rw [inputSize, eval_add, ← ih]
    rfl

theorem header_eq : (Word.header (B.instantiate n)).length = B.headerSize.eval n := by
  induction B <;> simp_all [instantiate, Word.header, headerSize]

end Blocks

namespace Description

variable (D : Description)

theorem gates_eval (w : List Bool) : (D.matrixAt w).gateCount = D.gates.eval w.length := by
  rw [matrixAt, Verifier.circuit_gates]
  simp only [gates, space, eval_mul, eval_add, eval_X, eval_one, eval_C, Verifier.capacity, width,
    prefixAt, Blocks.input_eq, fixedInput, List.length_append, ThresholdEncoding.unary_length]

theorem word_length (w : List Bool) : (D.word w).length ≤ D.lengthBound.eval w.length := by
  have h : (D.matrixAt w).formulaNodes ≤ (D.matrixAt w).gateCount * D.verifier.gateMax :=
    D.verifier.circuit_nodes _ _ _
  refine (Word.circuit_length (D.prefixAt w) (D.matrixAt w)).trans ?_
  have hh : (Word.header (D.prefixAt w)).length = D.blocks.headerSize.eval w.length := D.blocks.header_eq _
  have hi : (Word.order (D.prefixAt w)).width = D.blocks.inputSize.eval w.length := D.blocks.input_eq _
  simp only [lengthBound, eval_mul, eval_add, eval_ofNat, eval_C, ← D.gates_eval, ← hh, ← hi]
  gcongr
  exact h

theorem matrix_correct (ht : D.Total) (w : List Bool) (a : Assignments (D.prefixAt w)) :
    (D.matrixAt w).eval (Word.flat (D.prefixAt w) a) = D.accepts w a := by
  apply Bool.eq_iff_iff.mpr
  unfold accepts
  rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := ht w (Word.flat (D.prefixAt w) a)
    have eq : (D.matrixAt w).eval (Word.flat (D.prefixAt w) a) = b :=
      D.verifier.circuit_eval _ _ _ _ hb
    have eb : b = true := eq.symm.trans h
    exact eb ▸ hb
  · exact fun h => D.verifier.circuit_eval _ _ _ _ h

theorem word_correct {L : List Bool → Prop} (h : D.Defines L) (w : List Bool) :
    Word.truth D.depthBound (D.word w) = characteristic L w := by
  have hd : D.depthBound = depth (D.prefixAt w) + 1 := congrArg (· + 1) (D.blocks.depth_eq w.length).symm
  rw [hd]
  refine (Word.circuit_truth (D.prefixAt w) (D.matrixAt w)).trans ?_
  have he := funext (D.matrix_correct h.1 w)
  exact (congrArg (trueFor (D.prefixAt w)) he).trans (h.2 w)

theorem coin_bound (w : List Bool) : Word.tapeSize (D.word w).length D.depthBound ≤ D.coins.eval w.length := by
  rw [Word.tape_polynomial, coins, eval_comp]
  exact RawSATBatch.nat_polynomial_eval_monotone _ (D.word_length w)

theorem query_error {L : List Bool → Prop} (h : D.Defines L) (w : List Bool) :
    3 * eventCount (Transcript (D.coins.eval w.length))
      (fun t => wordCircuitParity (D.query w t) ≠ characteristic L w) ≤
        Fintype.card (Transcript (D.coins.eval w.length)) := by
  rw [← D.word_correct h w]
  exact Word.reduce_error D.depthBound (D.word w) (D.coin_bound w)

theorem query_length : ∃ p : Polynomial Nat, ∀ (w : List Bool) (k : Nat) (t : Transcript k),
    (D.query w t).length ≤ p.eval w.length := by
  obtain ⟨p, hp⟩ := Word.reduce_length D.depthBound
  refine ⟨p.comp D.lengthBound, fun w k t => ?_⟩
  rw [eval_comp]
  exact (hp (D.word w) k t).trans (RawSATBatch.nat_polynomial_eval_monotone p (D.word_length w))

end Description

/-- A fixed polynomial-time predicate and a fixed polynomial quantifier
schedule yield one circuit parity word. These bounds concern the random
tape and the query size. They do not measure the generator's running time. -/
theorem hierarchy_query (L : List Bool → Prop) (h : InPH L) :
    ∃ (D : Description) (length : Polynomial Nat), D.Defines L ∧ ∀ w : List Bool,
      (∀ t : Transcript (D.coins.eval w.length), (D.query w t).length ≤ length.eval w.length ∧
        ∃ C, readParityCircuit (D.query w t) = some C) ∧
      3 * eventCount (Transcript (D.coins.eval w.length))
        (fun t => wordCircuitParity (D.query w t) ≠ characteristic L w) ≤
          Fintype.card (Transcript (D.coins.eval w.length)) := by
  obtain ⟨D, hd⟩ := h
  obtain ⟨p, hp⟩ := D.query_length
  exact ⟨D, p, hd, fun w => ⟨fun t => ⟨hp w _ t, Word.reduce_valid _ _ t⟩, D.query_error hd w⟩⟩

end NPOracle.TodaExistential.Timed
