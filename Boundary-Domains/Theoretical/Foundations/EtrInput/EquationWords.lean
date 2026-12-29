import Statement.Foundations.EtrInput.BinaryEquations

/-! # Both word encodings share a stream of arithmetic tokens -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

theorem original (p : Term) : expressionCode p = (tokens p).flatMap oldWord := by
  induction p with
  | coord x => simp [expressionCode,tokens,oldWord]
  | const q => simp [expressionCode,tokens,oldWord]
  | plus _ _ h g | times _ _ h g =>
    simp [expressionCode,tokens,oldWord,h,g]

theorem replaced (p : Term) : text (rewrite p) = (tokens p).flatMap newWord := by
  induction p with
  | coord x => simp [rewrite,text,tokens,newWord]
  | const q => simp [rewrite,text,tokens,newWord,oldWord]
  | plus _ _ h g | times _ _ h g =>
    simp [rewrite,text,tokens,newWord,oldWord,h,g]

theorem token_length (t : Token) : 0 < (oldWord t).length := by
  cases t <;> simp [oldWord]

theorem token_count (l : List Token) : l.length ≤ (l.flatMap oldWord).length := by
  induction l with
  | nil => exact le_rfl
  | cons t ts ih =>
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    have h := token_length t
    omega

end BoundaryDomains.EtrInput
