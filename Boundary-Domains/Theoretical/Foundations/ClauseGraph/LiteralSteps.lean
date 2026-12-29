import Statement.Foundations.ClauseGraph.CodePositions
import Theoretical.Foundations.EtrInput.LocateRecords
import Theoretical.Foundations.EtrInput.ReadLiterals

/-! # Locating the sign and name of each literal in the input word -/

noncomputable section
namespace BoundaryDomains.ThreeCNF

open Effective FiniteTest
open scoped Classical

theorem literal_boundary (u : List Bool) (l : Literal) (v : List Bool) :
    advance (u ++ (literalWord l ++ v)) u.length = (u ++ literalWord l).length := by
  simpa [advance,literalWord] using EtrInput.after_field (u ++ [l.2]) v l.1

theorem literal_value (u : List Bool) (l : Literal) (v : List Bool) :
    let w := u ++ (literalWord l ++ v)
    (EtrInput.wordAt w (u.length+1),w[u.length]?.getD false) = l := by
  apply Prod.ext
  · simpa [literalWord] using EtrInput.field_read (u ++ [l.2]) v l.1
  · dsimp
    rw [List.getElem?_append_right (le_refl _),Nat.sub_self]
    rfl

theorem probe_entry (p : Formula) (i : Fin (p.rows*3)) :
    probe p i.val = p.entry i := by
  have hi : i.val < (List.ofFn p.entry).length := by simp
  have he := EtrInput.present_record (f:=literalWord) (unitCode p.rows) _ hi
  unfold probe formulaCode position EtrInput.start
  rw [he,literal_value,List.getElem_ofFn]

theorem bit_correct (p : Formula) (i j : Fin (p.rows*3)) :
    conflictAt p i.val j.val ↔ (graph p).G.Adj i j := by
  change conflictAt p i.val j.val ↔ edgeBit p i j = true
  rw [conflictAt,edgeBit,decide_eq_true_eq,probe_entry p i,probe_entry p j]
  simp only [ne_eq,Fin.val_inj]

end BoundaryDomains.ThreeCNF
