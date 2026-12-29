import Theoretical.Foundations.ClauseGraph.ShortReader
import Theoretical.Foundations.ClauseGraph.ClausePadding
import Theoretical.Foundations.FiniteTestFormula.WordPrefix

/-! # Writing the new clause count and the literals in occurrence order -/

noncomputable section
namespace BoundaryDomains.ThreeCNF

open Finset Filter Topology
open scoped Classical ComplexOrder

open Bounded
open FiniteTest hiding Test
open EtrInput

theorem pad_header : Emit (base shortCode) (fun p => unitCode (pad p).rows) := by
  let f := fun c => List.replicate (expandClause c).length true
  let g := fun w i => if unaryAt w i = 0 then [true,true] else [true]
  have hc : ∀ u c v, g (u ++ (shortWord c ++ v)) u.length = f c := by
    intro u c v
    cases c <;> simp only [g,f,shortWord,List.append_assoc,read_head] <;> rfl
  have he := emit_short_list hc (Emit.ite ((read_unary short_position).eq (.const 0))
    (.literal [true,true]) (.literal [true]))
  apply (he.append (.literal [false])).ext
  intro p
  have hh : p.flatMap f = List.replicate (p.flatMap expandClause).length true := by
    induction p with
    | nil => rfl
    | cons c p ih =>
      rw [List.flatMap_cons,ih,List.flatMap_cons,List.length_append,List.replicate_add]
  rw [hh]
  rfl

theorem pad_word : Emit (base shortCode) (fun p => formulaCode (pad p)) := by
  have he := emit_short_list expand_at (emit_expanded short_position)
  apply (pad_header.append he).ext
  intro p
  rw [formulaCode,pad,triple_list]
  rw [List.flatMap_assoc,List.flatMap_assoc]
  apply congrArg (fun h : ShortClause → Bits =>
    unitCode (pad p).rows ++ p.flatMap h)
  funext c
  exact List.flatMap_assoc

end BoundaryDomains.ThreeCNF
