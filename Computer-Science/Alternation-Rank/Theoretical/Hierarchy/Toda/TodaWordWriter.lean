import Theoretical.Hierarchy.Toda.TodaGateWriter

namespace NPOracle.TodaExistential

open BitEmit ThresholdEncoding Quantifiers ParityBatchOneQuery

namespace Word

private theorem earlier_index (g : Nat) (qs : Quantifiers) (i : Inputs qs) :
    ((order (extend g qs)).index (earlier g qs i)).val = ((order qs).index i).val := by
  induction qs with
  | done => exact i.elim
  | existsBits n q ih | forallBits n q ih =>
    rcases i with i|i
    · rfl
    · exact congrArg (n + ·) (ih i)

private theorem later_index (g : Nat) (qs : Quantifiers) (i : Fin g) :
    ((order (extend g qs)).index (later g qs i)).val = (order qs).width + i.val := by
  induction qs with
  | done => exact (Nat.zero_add _).symm
  | existsBits n q ih | forallBits n q ih =>
    exact (congrArg (n + ·) ih).trans (Nat.add_assoc _ _ _).symm

theorem trace_index (qs : Quantifiers) (g : Nat) (i : Fin ((order qs).width + g)) :
    (traceWire qs g i).val = i.val := by
  obtain ⟨j|j, rfl⟩ := (finSumFinEquiv (m := (order qs).width) (n := g)).surjective i
  · rw [traceWire, Equiv.symm_apply_apply, Sum.elim_inl, Function.comp_apply, earlier_index,
      Equiv.apply_symm_apply]
    rfl
  · rw [traceWire, Equiv.symm_apply_apply, Sum.elim_inr, later_index]
    rfl

private theorem extend_code (g : Nat) (qs : Quantifiers) :
    header (extend g qs) = header qs ++ (false :: unary g) := by
  induction qs <;> simp_all [extend, header]

theorem circuit_code (qs : Quantifiers) (C : BooleanCircuit (order qs).width) :
    encode (fromCircuit qs C) =
      (header qs ++ (false :: unary C.gateCount)) ++ encodeFormula (validTraceFormula C) := by
  simp only [encode, fromCircuit, extend_code]
  congr 1
  generalize validTraceFormula C = f
  induction f with
  | literal => rfl
  | input i => simp only [UnboundedFormula.renameInputs, encodeFormula, trace_index]
  | neg _ ih | all _ ih | any _ ih => simp only [UnboundedFormula.renameInputs, encodeFormula, ih]

end Word

namespace Timed

theorem Blocks.header_writer (B : Blocks) :
    Computes (fun w => Word.header (B.instantiate w.length)) := by
  induction B with
  | done => exact constant []
  | existsBits p tail ih => exact BitEmit.append (literal false) (BitEmit.append (unary_polynomial p) ih)
  | forallBits p tail ih => exact BitEmit.append (literal true) (BitEmit.append (unary_polynomial p) ih)

theorem Description.word_writer (D : Description) : Computes D.word := by
  obtain ⟨p,hp⟩ := D.output_polynomial
  have port : Computes (fun w => unary (D.matrixAt w).output.val) := by
    simp only [hp]
    exact unary_polynomial p
  have width : Computes (fun w => unary (D.width w)) := by
    simp only [width, prefixAt, Blocks.input_eq]
    exact unary_polynomial _
  have body := trace_formula D.matrixAt D.gates D.gates_eval width D.gate_writer port
  have hg : Computes (fun w => unary (D.matrixAt w).gateCount) := by
    simp only [gates_eval]
    exact unary_polynomial _
  have front := BitEmit.append D.blocks.header_writer (BitEmit.append (literal false) hg)
  have e : D.word = fun w =>
      (Word.header (D.prefixAt w) ++ (false :: unary (D.matrixAt w).gateCount)) ++
      encodeFormula (validTraceFormula (D.matrixAt w)) := funext fun w => Word.circuit_code _ _
  rw [e]
  exact BitEmit.append front body

theorem quantified_reduction {L : List Bool → Prop} (hl : InPH L) :
    ∃ (d : Nat) (G : SATQueryCertificate.Generator), ∀ w,
      Word.truth d (G.generate w) = BitOracleTime.characteristic L w := by
  obtain ⟨D,hD⟩ := hl
  obtain ⟨G,hG⟩ := D.word_writer
  exact ⟨D.depthBound,G,fun w => by rw [hG]; exact D.word_correct hD w⟩

end Timed
end NPOracle.TodaExistential
