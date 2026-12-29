import Statement.Foundations.EtrInput.BitRecords
import Theoretical.Foundations.FiniteTestFormula.PacketCorrect
import Theoretical.Foundations.FiniteTestFormula.ReadTags

/-! # Exact endpoints of delimited fields and their bounded-loop programs -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

theorem after_unary (p s : Bits) (k : ℕ) :
    afterUnary (p ++ (unitCode k ++ s)) p.length = (p ++ unitCode k).length := by
  rw [afterUnary,read_head,List.length_append,unit_length]

theorem after_field (p s u : Bits) :
    afterField (p ++ (fieldCode u ++ s)) p.length = (p ++ fieldCode u).length := by
  rw [afterField,fieldCode,List.append_assoc (unitCode u.length),after_unary,read_head,
    ← List.append_assoc,← List.length_append]

theorem quick_unary (hx : Quick S x) :
    Quick S (fun a => afterUnary (S a).word (x a)) :=
  hx.add (read_unary hx).succ

theorem quick_field (hx : Quick S x) :
    Quick S (fun a => afterField (S a).word (x a)) :=
  (quick_unary hx).add (read_unary hx)

theorem quick_unaries (hx : Quick S x) (m : ℕ) :
    Quick S (fun a => (afterUnary (S a).word)^[m] (x a)) := by
  induction m with
  | zero => exact hx
  | succ m ih => exact (quick_unary ih).ext (fun _ => (Function.iterate_succ_apply' _ _ _).symm)

theorem quick_fields (hx : Quick S x) (m : ℕ) :
    Quick S (fun a => (afterField (S a).word)^[m] (x a)) := by
  induction m with
  | zero => exact hx
  | succ m ih => exact (quick_field ih).ext (fun _ => (Function.iterate_succ_apply' _ _ _).symm)

end BoundaryDomains.EtrInput
