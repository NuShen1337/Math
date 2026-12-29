import Theoretical.Foundations.EtrInput.SymbolPositions
import Theoretical.Foundations.EtrInput.FlatRecords

/-! # The prefix-to-prefix translation runs in polynomial time -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

theorem before_end {l : List Token} {j : ℕ} :
    start oldWord [] l j < (l.flatMap oldWord).length ↔ j < l.length := by
  constructor
  · intro h
    by_contra! hj
    simp [start,prefixBits,List.take_of_length_le hj] at h
  · intro hj
    have h : l.flatMap oldWord = prefixBits oldWord [] l j ++
        (oldWord l[j] ++ (l.drop (j+1)).flatMap oldWord) :=
      present_record [] l hj
    conv_rhs => rw [h,List.length_append,List.length_append]
    exact Nat.lt_add_of_pos_right (Nat.add_pos_left (token_length _) _)

theorem rewrite_emit : Emit (base expressionCode) (fun p => text (rewrite p)) := by
  refine (emit_records (s := tokens) (f := newWord) (S := base expressionCode)
    Quick.length ?_ ?_).ext (fun p => (replaced p).symm)
  · intro p
    exact (token_count _).trans_eq (congrArg List.length (original p).symm)
  · apply (Emit.ite (token_position.lt Quick.length)
      (emit_symbol token_position) (Emit.literal [])).ext
    rintro ⟨p,j⟩
    change (if start oldWord [] (tokens p) j < (expressionCode p).length then
      tokenImage (expressionCode p) (start oldWord [] (tokens p) j) else []) = _
    simp only [original,before_end]
    by_cases h : j < (tokens p).length
    · rw [ite_eq_left h,dite_eq_left h]
      have he : (tokens p).flatMap oldWord = prefixBits oldWord [] (tokens p) j ++
          (oldWord (tokens p)[j] ++ ((tokens p).drop (j+1)).flatMap oldWord) :=
        present_record [] _ h
      rw [he,start,token_output]
    · rw [ite_eq_right h,dite_eq_right h]

end BoundaryDomains.EtrInput
