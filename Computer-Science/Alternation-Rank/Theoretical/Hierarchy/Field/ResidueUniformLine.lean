import Theoretical.Hierarchy.Field.ResidueUniformQuery
import Theoretical.Hierarchy.Field.ResidueUniformAffine

namespace NPOracle.BinaryResidue.Uniform

open BinaryIrreducible BitEmit

open LocalArithmetization LocalArithmetization.CoordinateCircuit ThresholdEncoding

variable {A : Type} {s : A → List Bool} {h w g n : A → Nat}
  {p x : ∀ a, Coefficients (h a)}

open RawParityWitnessVerifierTM

theorem Prefix.ofFn (hn : Counts s n) (f : ∀ a, Fin (n a) → Coefficients (h a))
    (hf : Writes (rowInput s n) (fun z => coeffs (f z.1 z.2))) :
    Prefix s (fun a => List.ofFn (f a)) := by
  refine ⟨hn.same (fun _ => List.length_ofFn.symm), ?_⟩
  let m := fun a => (List.ofFn (f a)).length
  let u := fun z : Rows m => (⟨z.1, Fin.cast List.length_ofFn z.2⟩ : Rows n)
  refine (hf.reindex u).eq fun z => ?_
  simp only [List.get_eq_getElem,List.getElem_ofFn,u]
  rfl

theorem line_query (hn : Counts s n) (hw : Counts s w) (hh : Counts s h)
    (size : Counts s (fun a => 2^h a)) (pos : ∀ a, 0 < h a)
    (hp : Writes s (fun a => coeffs (p a))) {cs : A → List Constraint} (gates : GateRows s cs)
    {d : A → Nat} (nodes : ∀ a, Fin (d a) → Coefficients (h a))
    (hnodes : Writes (rowInput s d) (fun z => coeffs (nodes z.1 z.2)))
    (source : ∀ a, Transcript (n a)) (hx : Writes s (fun a => List.ofFn (source a)))
    (direction : ∀ a, Fin (n a) → Coefficients (h a))
    (hd : Writes (rowInput s n) (fun z => coeffs (direction z.1 z.2))) :
    Writes (rowInput s (fun a => d a * h a)) (fun z =>
      rawResidueQuery (w z.1) (p z.1) (finProdFinEquiv.symm z.2).2 (cs z.1)
        (List.ofFn (affinePointCode (p z.1) (source z.1)
          (nodes z.1 (finProdFinEquiv.symm z.2).1) (direction z.1)))) := by
  let k := fun a => d a * h a
  let m := fun z : Rows k => n z.1
  have slot := Counts.column s k
  have node := hnodes.pull (fun z : Rows k => ⟨z.1,(finProdFinEquiv.symm z.2).1⟩)
    ((slot.div (hh.row k)).unary.append ((Writes.input s).row k))
  have dir := hd.pull (fun z : Rows m => ⟨z.1.1,z.2⟩)
    ((Counts.column (rowInput s k) m).unary.append (((Writes.input s).row k).row m))
  have point := affine_point (hh.row k) (size.row k) (fun z => pos z.1) (hp.row k)
    (fun z => source z.1) (hx.row k) node (fun z => direction z.1) dir
  have pref := Prefix.ofFn (hn.row k) (fun z => affinePointCode (p z.1) (source z.1)
    (nodes z.1 (finProdFinEquiv.symm z.2).1) (direction z.1)) point
  exact raw_query_writer (hw.row k) (hh.row k) (size.row k) (fun z => pos z.1) (hp.row k) pref
    (gates.pull Sigma.fst ((Writes.input s).row k)) (fun z => (finProdFinEquiv.symm z.2).2)
    (slot.mod (hh.row k))

theorem parity_queries (hn : Counts s n) (hh : Counts s h)
    (size : Counts s (fun a => 2^h a)) (pos : ∀ a, 0 < h a)
    (hp : Writes s (fun a => coeffs (p a))) (gates : GateRows s (fun a => parityConstraints (n a)))
    (nodes : ∀ a, Fin (degreeBound (parityConstraints (n a))+1) → Coefficients (h a))
    (hnodes : Writes (rowInput s (fun a => degreeBound (parityConstraints (n a))+1))
      (fun z => coeffs (nodes z.1 z.2)))
    (source : ∀ a, Transcript (n a)) (hx : Writes s (fun a => List.ofFn (source a)))
    (direction : ∀ a, Fin (n a) → Coefficients (h a))
    (hd : Writes (rowInput s n) (fun z => coeffs (direction z.1 z.2))) :
    Writes (rowInput s (fun a => (degreeBound (parityConstraints (n a))+1) * h a)) (fun z =>
      parityAffineQueries (n z.1) (p z.1) (nodes z.1) (source z.1) (direction z.1) z.2) := by
  have tail : Counts s (fun a => parityTailWidth (n a)) := by
    refine (hn.add (gates.length.sub (Counts.constant s 1))).same fun a => ?_
    simp only [parityConstraints,GateCircuit.constraints,List.length_append,List.length_ofFn,
      List.length_cons,List.length_nil,Nat.add_sub_cancel,parityTailWidth]
  exact line_query hn tail hh size pos hp gates nodes hnodes source hx direction hd

end NPOracle.BinaryResidue.Uniform
