import Statement.Inverse.AverageOrders.MultiplierData

/-! # Coordinates for the two real copies of a complex matrix -/

noncomputable section
namespace BoundaryDomains.Factor

open Matrix
open scoped Matrix.Norms.L2Operator Classical Matrix ComplexOrder ComplexConjugate

variable {d k m n : ℕ} {F : Coeff} {c : ℚ}

def sideIndex (m : ℕ) : Fin m ⊕ Fin m ≃ Fin m × Fin 2 where
  toFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
  invFun := fun v => if v.2 = 0 then .inl v.1 else .inr v.1
  left_inv := by rintro (i|j) <;> simp
  right_inv := by rintro ⟨i,j⟩;fin_cases j <;> rfl

def doubleIndex (m : ℕ) : Fin (m+m) ≃ Fin (m*2) :=
  finSumFinEquiv.symm.trans ((sideIndex m).trans finProdFinEquiv)

def twoReal (X : Square m) : Square (m*2) :=
  reindex (doubleIndex m) (doubleIndex m) (realify X)

end BoundaryDomains.Factor
