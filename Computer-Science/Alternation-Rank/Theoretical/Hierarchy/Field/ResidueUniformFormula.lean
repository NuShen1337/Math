import Theoretical.Hierarchy.Field.ResidueUniformInverse
import Theoretical.Hierarchy.Field.RawResidueQueryModel

namespace NPOracle.BinaryResidue.Uniform

open BinaryIrreducible BitEmit

open LocalArithmetization LocalArithmetization.CoordinateCircuit ThresholdEncoding

variable {A : Type} {s : A → List Bool} {h w g n : A → Nat}
  {p x : ∀ a, Coefficients (h a)}

theorem serialized_all {m : A → Nat} (hn : Counts s n)
    (f : ∀ a, Fin (n a) → UnboundedFormula (Fin (m a)))
    (hf : Writes (rowInput s n) (fun z => encodeFormula (f z.1 z.2))) :
    Writes s (fun a => encodeFormula (.all (f a))) :=
  ((Writes.fixed s [true,false,false]).append hn.unary).append
    (Writes.rows hn (fun a i => encodeFormula (f a i)) hf)

theorem serialized_both {f t : ∀ a, UnboundedFormula (Fin (n a))}
    (hf : Writes s (fun a => encodeFormula (f a))) (ht : Writes s (fun a => encodeFormula (t a))) :
    Writes s (fun a => encodeFormula (.both (f a) (t a))) := by
  refine (((Writes.fixed s ([true,false,false] ++ unary 2)).append hf).append ht).eq fun a => ?_
  simp [encodeFormula,UnboundedFormula.both,List.finRange_succ]

theorem serialized_any (f : ∀ a, List (UnboundedFormula (Fin (n a))))
    (len : Counts s (fun a => (f a).length))
    (body : Writes s (fun a => (f a).flatMap encodeFormula)) :
    Writes s (fun a => encodeFormula (anyList (f a))) := by
  refine (((Writes.fixed s [true,false,true]).append len.unary).append body).eq fun a => ?_
  have get : (List.finRange (f a).length).map (fun i => (f a)[i.val]) = f a := by
    rw [← List.ofFn_eq_map,List.ofFn_getElem]
  conv_rhs => rw [anyList,encodeFormula,← List.flatMap_map, get]

theorem over_field (size : Counts s (fun a => 2^h a))
    (f : ∀ a, Coefficients (h a) → List Bool)
    (hf : Writes (rowInput s (fun a => 2^h a)) (fun z => f z.1 (entry (h z.1) z.2.val))) :
    Writes s (fun a => (coefficientVectors (h a)).flatMap (f a)) := by
  refine (Writes.rows size (fun a i => f a (entry (h a) i.val)) hf).eq fun a => ?_
  rw [order,← map_range,List.map_map,List.flatMap_map]
  rfl

theorem code_writer (hw : Counts s w) (hh : Counts s h)
    (j : ∀ a, Fin (g a+1)) (hj : Counts s (fun a => (j a).val))
    (hx : Writes s (fun a => coeffs (x a))) :
    Writes s (fun a => encodeFormula (codeEquals (w := w a) (vectorCode (h a)) (j a) (x a))) := by
  unfold codeEquals
  apply serialized_all hh
  have i := Counts.column s h
  have addr := (hw.row h).add (i.add ((hh.row h).mul (hj.row h)))
  have atom := (Writes.fixed _ [false,true,false]).append addr.unary
  have bit := Tests.digit (f := fun z : Rows h => vectorCode _ (x z.1)) (hx.row h) (fun z => z.2) i
  refine (Writes.branch bit atom ((Writes.fixed _ [false,true,true]).append atom)).eq fun z => ?_
  cases e : vectorCode (h z.1) (x z.1) z.2 <;>
    simp [encodeFormula,productWire,finProdFinEquiv_apply_val]

theorem output_writer (hw : Counts s w) (hg : Counts s g)
    (hh : Counts s h) (size : Counts s (fun a => 2^h a))
    (i : ∀ a, Fin (h a)) (hi : Counts s (fun a => (i a).val)) :
    Writes s (fun a => encodeFormula (residueOutputFormula (w := w a) (gates := g a) (i a))) := by
  unfold residueOutputFormula
  apply serialized_any
  · exact size.same fun a => by simp [order]
  let k := fun a => 2^h a
  simp only [List.flatMap_map]
  apply over_field size
  have x := entry_writer (hh.row k) (size.row k) (Counts.column s k)
  have b := Tests.digit (f := fun z : Rows k => vectorCode _ (entry (h z.1) z.2.val)) x
    (fun z => i z.1) (hi.row k)
  have code := code_writer (g := fun z : Rows k => g z.1) (hw.row k) (hh.row k)
    (fun z => Fin.last (g z.1)) (hg.row k) x
  refine (Writes.branch b code (Writes.fixed _ [false,false,false])).eq fun z => ?_
  rw [apply_ite encodeFormula]
  rfl

end NPOracle.BinaryResidue.Uniform
