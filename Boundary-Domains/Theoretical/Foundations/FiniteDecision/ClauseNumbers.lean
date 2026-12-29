import Statement.Foundations.FiniteDecision.InversionTape
import Theoretical.Foundations.FiniteTestSteps.RowCodes

/-! # Surjectivity of the input numbering including the empty system -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem slot_valid {n : ℕ} (h : 0 < n) (i : Fin n) : slotAt h i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem clause_valid {n : ℕ} (h : 0 < n) (x : Clause (Fin n)) :
    unpackClause h (clauseNumber x) = x := by
  cases x <;> simp [unpackClause,clauseNumber,slot_valid]

theorem empty_clause (x : Clause (Fin 0)) : False := by
  cases x with
  | one i | plus i _ _ | inv i _ => exact Fin.elim0 i

theorem tape_onto : Function.Surjective readTape := by
  rintro ⟨v,m,f⟩
  by_cases hv : 0 < v
  · obtain ⟨c,hc⟩ := item_all (fun i => clauseNumber (f i))
    refine ⟨(v,m,c),?_⟩
    simp only [readTape,dite_eq_left hv]
    congr 1
    funext i
    rw [hc,clause_valid]
  · have he := Nat.eq_zero_of_not_pos hv
    subst v
    have hm : m = 0 := Nat.eq_zero_of_not_pos (fun h => empty_clause (f ⟨0,h⟩))
    subst m
    refine ⟨(0,0,0),?_⟩
    simp only [readTape,dite_eq_right hv]
    congr 1
    exact Subsingleton.elim _ _

end BoundaryDomains.FiniteTest
