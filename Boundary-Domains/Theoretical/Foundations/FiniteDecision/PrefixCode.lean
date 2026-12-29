import Statement.Foundations.FiniteDecision.InversionData

/-! # Uniqueness of delimited words -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {s t a b : List Bool}

theorem unit_prefix :
    unitCode m ++ s = unitCode n ++ t ↔ m = n ∧ s = t := by
  induction m generalizing n with
  | zero => cases n <;> simp [unitCode,List.replicate_succ]
  | succ m ih =>
    cases n with
    | zero => simp [unitCode,List.replicate_succ]
    | succ n =>
      have h (k : ℕ) : unitCode (k+1) = true :: unitCode k := by
        simp [unitCode,List.replicate_succ]
      simp only [h,List.cons_append,List.cons.injEq,true_and,ih,Nat.succ.injEq]

theorem field_prefix :
    fieldCode a ++ s = fieldCode b ++ t ↔ a = b ∧ s = t := by
  unfold fieldCode
  rw [List.append_assoc,List.append_assoc,unit_prefix]
  exact ⟨fun h => List.append_inj h.2 h.1, by rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩⟩

theorem unit_length (n : ℕ) : (unitCode n).length = n+1 := by simp [unitCode]

end BoundaryDomains.FiniteTest
