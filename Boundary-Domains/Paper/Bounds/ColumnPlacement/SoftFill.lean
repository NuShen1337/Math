import Paper.Bounds.ColumnPlacement.PackedColumns

/-! # A real packing gives quadratic error in the edge tolerance -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem soft_fill [Fintype V] {P : Table V d} (hp : Fits .real G r P)
    (hd : 0 < d) (hb : 0 < b) (hk : 0 < k) :
    ∃ (s : ℕ) (T : Finset (Fin s)) (Z : Cells V b k s), 0 < s ∧ d ∣ s ∧
      ((mask T).rank : ℝ)/s = min 1 (score P / ((k : ℝ)/b)) ∧ Admissible .real Z ∧
      0 ≤ defect G Z - k • (1-mask T) ∧ defect G Z - k • (1-mask T) ≤
        ((Fintype.card (Edge G) : ℝ)*b^2*k^2*r^2) • (1 : Square s) := by
  obtain ⟨s,T,Z,hs,hds,ht,hz,hl,hu⟩ := packed_columns hp hd hb hk
  exact ⟨s,T,Z,hs,hds,by rwa [mask_rank],hz,hl,hu⟩

end BoundaryDomains.Bounds.Capacity
