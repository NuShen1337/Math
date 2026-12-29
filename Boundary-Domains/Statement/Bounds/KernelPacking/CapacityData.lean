import Statement.Bounds.KernelPacking.PackingData

/-! # Assignments by unitary means and a coordinate support -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

def Admissible (F : Coeff) (Z : Cells V b k s) : Prop :=
  ∀ i j, ∃ U W : unitary (Square s), Entries F U.val ∧ Entries F W.val ∧
    Z i j + Z i j = U.val + W.val

def mask (T : Finset (Fin s)) : Square s :=
  diagonal fun i => if i ∈ T then 1 else 0

def gapBlock (k : ℕ) (T : Finset (Fin s)) : Square s :=
  k • (1 - mask T)

end BoundaryDomains.Bounds.Capacity
