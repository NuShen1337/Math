import Statement.Inverse.Construction.ClockData
import Statement.Foundations.Experiments.Definitions

/-! # The two ordered lists for the clock equation -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Ordered
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d p q : ℕ} {x y a b c γ : ℝ} {A R H Y Z : Square d}

def interleave (d : ℕ) : Fin d ⊕ Fin d ≃ Fin (d+d) :=
  let e : Fin d ⊕ Fin d ≃ Fin d × Fin 2 :=
    { toFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
      invFun := fun (i,j) => if j = 0 then .inl i else .inr i
      left_inv := by intro x; cases x <;> simp
      right_inv := by rintro ⟨i,j⟩; fin_cases j <;> simp }
  e.trans (finProdFinEquiv.trans (finCongr (Nat.mul_two d)))

def twiceList (a : Fin d → ℝ) (i : Fin (d+d)) : ℝ := a ⟨i.val / 2, by omega⟩

def fillOnes (a : Fin d → ℝ) (i : Fin (d+d)) : ℝ :=
  if hi : i.val < d then a ⟨i.val,hi⟩ else 1

def blockError (p q : ℕ) (R H : Square d) (W : unitary (Square (d+d))) : Square (d+d) :=
  let Y := reading p q R H
  W.val * diagonalPair (Y,Y) * star W.val - diagonalPair ((1 : Square d),nextReading p q R H)

end BoundaryDomains.Clock
