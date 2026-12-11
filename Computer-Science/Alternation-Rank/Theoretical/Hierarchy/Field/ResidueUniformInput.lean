import Theoretical.Hierarchy.Field.ResidueUniformFormula
import Theoretical.Hierarchy.Field.ResidueUniformQueryModel

namespace NPOracle.BinaryResidue.Uniform

open BinaryIrreducible BitEmit

open LocalArithmetization LocalArithmetization.CoordinateCircuit ThresholdEncoding

variable {A : Type} {s : A → List Bool} {h w g n : A → Nat}
  {p x : ∀ a, Coefficients (h a)}

variable {history : ∀ a, List (Coefficients (h a))}

theorem Prefix.pull {B : Type} {t : B → List Bool} (hh : Prefix s history)
    (u : B → A) (hu : Writes t (fun b => s (u b))) : Prefix t (fun b => history (u b)) := by
  let m := fun b => (history (u b)).length
  exact ⟨hh.length.pull u hu, hh.read.pull (fun z : Rows m => ⟨u z.1,z.2⟩)
    ((Counts.column t m).unary.append (hu.row m))⟩

theorem input_writer (g : A → Nat) (hw : Counts s w) (hh : Counts s h)
    (hist : Prefix s history) (hn : Counts s n) (hx : Writes s (fun a => coeffs (x a))) :
    Writes s (fun a => encodeFormula (residueInputEquals (w := w a) (gates := g a)
      (history a) (n a) (x a))) := by
  apply Writes.decideCases (hn.lt hist.length)
  · let B := {a // n a < (history a).length}
    let u := fun b : B => b.val
    have y := hist.read.pull (fun b : B => ⟨b.val,n b.val,b.property⟩)
      (((hn.unary.append (Writes.input s))).reindex u)
    have bit := equal_writer (hn := hh.reindex u) y (hx.reindex u)
    refine ((Writes.fixed _ [false,false]).append bit).eq fun b => ?_
    rw [residueInputEquals,List.getElem?_eq_getElem b.property]
    rfl
  · have j := hn.sub hist.length
    have z := zero_writer hh
    have one := one_writer hh
    have atom := (Writes.fixed s [false,true,false]).append j.unary
    have wire := Writes.branch (equal_writer hh hx z) ((Writes.fixed s [false,true,true]).append atom)
      (Writes.branch (equal_writer hh hx one) atom (Writes.fixed s [false,false,false]))
    have pad := (Writes.fixed s [false,false]).append (equal_writer hh z hx)
    refine ((Writes.branch (j.lt hw) wire pad).reindex Subtype.val).eq fun b => ?_
    rw [residueInputEquals,List.getElem?_eq_none (Nat.le_of_not_gt b.property)]
    by_cases inside : n b.val - (history b.val).length < w b.val
    · simp only [inside,decide_true,ite_true,dite_eq_left]
      simp only [apply_ite encodeFormula]
      rfl
    · simp only [inside,decide_false,Bool.false_eq_true,ite_false]
      rfl

end NPOracle.BinaryResidue.Uniform
