import Statement.Foundations.ClauseGraph.ShortScan
import Theoretical.Foundations.ClauseGraph.LiteralSteps
import Theoretical.Foundations.ClauseGraph.RecordPrefix

/-! # Decoding and copying the three possible literal positions -/

noncomputable section
namespace BoundaryDomains.ThreeCNF

open Finset Filter Topology
open scoped Classical ComplexOrder

open Bounded
open FiniteTest hiding Test
open EtrInput

theorem short_prefix {a b : ShortClause} {s t : Bits} :
    shortWord a ++ s = shortWord b ++ t ↔ a = b ∧ s = t := by
  cases a <;> cases b <;> simp [shortWord,literals,unit_prefix,literal_prefix,and_assoc]

theorem short_injective : Function.Injective shortCode := by
  intro p q h
  have he := (unit_prefix.mp h).2
  clear h
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons c q => simp [shortWord,unitCode] at he
  | cons c p ih =>
    cases q with
    | nil => simp [shortWord,unitCode] at he
    | cons d q =>
      rw [List.flatMap_cons,List.flatMap_cons,short_prefix] at he
      rw [he.1,ih he.2]

theorem copy_literal (u : Bits) (l : Literal) (v : Bits) :
    copyLiteral (u ++ (literalWord l ++ v)) u.length = literalWord l := by
  rw [copyLiteral,literal_boundary,List.length_append,Nat.add_sub_cancel_left,slice_read]

theorem short_end (u : Bits) (c : ShortClause) (v : Bits) :
    shortEnd (u ++ (shortWord c ++ v)) u.length = (u ++ shortWord c).length := by
  cases c <;> simp only [shortEnd,shortWord,literals,List.length_cons,List.length_nil,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,read_head,after_unary]
  all_goals norm_num only [ite_eq_left,ite_eq_right,Nat.succ_ne_zero,Nat.succ_inj,reduceCtorEq]
  all_goals repeat first | rw [literal_boundary] | rw [← List.append_assoc]

theorem expand_at (u : Bits) (c : ShortClause) (v : Bits) :
    expandAt (u ++ (shortWord c ++ v)) u.length = paddedBlock c := by
  cases c <;> simp only [expandAt,shortWord,literals,List.length_cons,List.length_nil,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,read_head,after_unary]
  all_goals norm_num only [ite_eq_left,ite_eq_right,Nat.succ_ne_zero,Nat.succ_inj,reduceCtorEq]
  all_goals repeat first | rw [copy_literal] | rw [literal_boundary] | rw [← List.append_assoc]
  all_goals simp [paddedBlock,expandClause,List.ofFn_succ,triple,List.append_assoc]

end BoundaryDomains.ThreeCNF
