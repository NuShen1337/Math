import Statement.Foundations.EtrInput.BinaryClauses
import Theoretical.Foundations.FiniteDecision.PrefixCode

/-! # Separators and injectivity of the ordinary clause list -/

noncomputable section
namespace BoundaryDomains.EtrInput

open Bounded
open FiniteTest hiding Test
open scoped Classical

variable {A B V : Type} {S : Frame A} {x y i j n : A → ℕ}

theorem row_prefix {a b : Row} {s t : Bits} :
    rowWord a ++ s = rowWord b ++ t ↔ a = b ∧ s = t := by
  cases a <;> cases b <;> simp [rowWord,tag,field,field_prefix,and_assoc]

theorem rows_injective {p q : Rows} (h : p.flatMap rowWord = q.flatMap rowWord) : p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons a q => cases a <;> simp [rowWord,tag] at h
  | cons a p ih =>
    cases q with
    | nil => cases a <;> simp [rowWord,tag] at h
    | cons b q =>
      rw [List.flatMap_cons,List.flatMap_cons,row_prefix] at h
      rw [h.1,ih h.2]

theorem write_injective : Function.Injective write := by
  intro p q h
  exact rows_injective (unit_prefix.mp h).2

theorem positive_row (r : Row) : 0 < (rowWord r).length := by
  cases r <;> simp [rowWord,tag]

end BoundaryDomains.EtrInput
