import Statement.Foundations.EtrInput.NamesToIndices
import Theoretical.Foundations.EtrInput.SyntaxEquations
import Theoretical.Foundations.EtrInput.ClauseWords

/-! # Explicit linear and quadratic word bounds for the two translations -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

theorem formula_length (t : Term) : (text (rewrite t)).length ≤ 2*(expressionCode t).length := by
  induction t with
  | coord x =>
    simp only [text,rewrite,expressionCode,List.length_append,List.length_cons,
      List.length_nil,fieldCode,unit_length]
    omega
  | const q =>
    simp only [text,rewrite,expressionCode]
    omega
  | plus _ _ ih hk | times _ _ ih hk =>
    simp only [text,rewrite,expressionCode,List.length_append,List.length_cons,List.length_nil]
    omega

theorem clause_length (m : ℕ) (c : Clause (Fin (3*m+1))) : (clauseCode c).length ≤ 9*m+5 := by
  cases c <;> simp only [clauseCode,List.length_append,List.length_cons,List.length_nil,
    unit_length] <;> omega

theorem list_length (m : ℕ) (l : List (Clause (Fin (3*m+1)))) :
    (l.flatMap clauseCode).length ≤ l.length * (9*m+5) := by
  induction l with
  | nil => simp
  | cons a l h =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,add_mul,one_mul,add_comm]
    exact Nat.add_le_add h (clause_length _ _)

theorem compact_length (p : Rows) :
    (compact p).vars = 3*p.length+1 ∧ p.length ≤ (write p).length ∧
      (inversionCode (compact p)).length ≤ 9*p.length^2+9*p.length+3 := by
  refine ⟨rfl,?_,?_⟩
  · rw [write,List.length_append,unit_length]
    omega
  have h := list_length p.length (List.ofFn (compact p).clause)
  erw [List.length_ofFn] at h
  rw [inversionCode,List.length_append,List.length_append,unit_length,unit_length]
  refine (Nat.add_le_add_left h _).trans ?_
  dsimp only [compact]
  exact le_of_eq (by ring)

end BoundaryDomains.EtrInput
