import Theoretical.Hierarchy.Field.ResidueUniformConstraint

namespace NPOracle.BinaryResidue.Uniform

open BinaryIrreducible BitEmit

open LocalArithmetization LocalArithmetization.CoordinateCircuit ThresholdEncoding

variable {A : Type} {s : A → List Bool} {h w g n : A → Nat}
  {p x : ∀ a, Coefficients (h a)}

variable {cs : A → List Constraint} {history : ∀ a, List (Coefficients (h a))}

/-- The emitted word includes both copies of the arity and the output
wire. It is exactly the standalone encoding of the coordinate circuit. -/
theorem raw_query_writer (hw : Counts s w) (hh : Counts s h)
    (size : Counts s (fun a => 2^h a)) (pos : ∀ a, 0 < h a)
    (hp : Writes s (fun a => coeffs (p a))) (hist : Prefix s history)
    (gates : GateRows s cs) (i : ∀ a, Fin (h a)) (hi : Counts s (fun a => (i a).val)) :
    Writes s (fun a => rawResidueQuery (w a) (p a) (i a) (cs a) (history a)) := by
  let m := fun a => (cs a).length
  have arity := hw.add ((gates.length.add (Counts.constant _ 1)).mul hh)
  have beginWord := arity.unary.append ((Writes.fixed _ (unary 1)).append arity.unary)
  have initial := code_writer (g := m) hw hh (fun _ => 0) (Counts.constant _ 0) (one_writer hh)
  have output := output_writer hw gates.length hh size i hi
  have rows := constraint_writer (hw.row m) (hh.row m) (size.row m) (fun z => pos z.1)
    (hp.row m) (hist.pull Sigma.fst ((Writes.input s).row m))
    (g := fun z : Rows m => m z.1) (fun z => z.2) (Counts.column s m) gates.read 3
    (fun z => gates.bound z.1 _ (List.get_mem _ _))
  have allRows := serialized_all gates.length
    (fun a j => residueRowFormula (w := w a) (p a) (history a) ((cs a).get j) j) rows
  have formula := serialized_both initial (serialized_both allRows output)
  refine (beginWord.append formula).eq fun a => ?_
  have single {n : Nat} (f : UnboundedFormula (Fin n)) :
      ActualRankEncoding.encodeCircuit (BooleanCircuit.ofFormula f) = unary 1 ++ unary n ++ encodeFormula f := by
    simp [ActualRankEncoding.encodeCircuit, ActualRankEncoding.encodeFields, BooleanCircuit.ofFormula,
      List.finRange_succ]
  rw [rawResidueQuery,encodeParityCircuit,compileResidue,single]
  simp only [List.append_assoc]
  rfl

end NPOracle.BinaryResidue.Uniform
