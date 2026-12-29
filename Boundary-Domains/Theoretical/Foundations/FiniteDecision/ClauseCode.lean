import Theoretical.Foundations.FiniteDecision.PrefixCode

/-! # Decoding inversion clauses without ambiguity -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem clause_prefix {x y : Clause (Fin n)} {s t : List Bool} :
    clauseCode x ++ s = clauseCode y ++ t ↔ x = y ∧ s = t := by
  cases x <;> cases y <;>
    simp [clauseCode,List.append_assoc,unit_prefix,Fin.ext_iff,and_assoc]

theorem clauses_injective {xs ys : List (Clause (Fin n))}
    (h : xs.flatMap clauseCode = ys.flatMap clauseCode) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => cases y <;> simp [clauseCode] at h
  | cons x xs ih =>
    cases ys with
    | nil => cases x <;> simp [clauseCode] at h
    | cons y ys =>
      rw [List.flatMap_cons,List.flatMap_cons,clause_prefix] at h
      rw [h.1,ih h.2]

theorem inversion_injective : Function.Injective inversionCode := by
  rintro ⟨a,b,f⟩ ⟨c,d,g⟩ h
  simp only [inversionCode,List.append_assoc,unit_prefix] at h
  obtain ⟨rfl,rfl,h⟩ := h
  rw [List.ofFn_inj.mp (clauses_injective h)]

end BoundaryDomains.FiniteTest
