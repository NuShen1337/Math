import Paper.Bounds.ColumnPlacement.PackedColumns

/-! # Exact coordinate defect in a common multiple of the physical order -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Module
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace

variable {V I J : Type} {b k s d : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B L P Q : Square s} {u v : EuclideanSpace ℂ (Fin s)} {r t η δ : ℝ}

theorem exact_fill [Fintype V] {P : Table V d} (hp : Fits F G 0 P)
    (hd : 0 < d) (hb : 0 < b) (hk : 0 < k) :
    ∃ (s : ℕ) (T : Finset (Fin s)) (Z : Cells V b k s), 0 < s ∧ d ∣ s ∧
      ((mask T).rank : ℝ)/s = min 1 (score P / ((k : ℝ)/b)) ∧ Admissible F Z ∧
      defect G Z = k • (1-mask T) := by
  obtain ⟨s,T,Z,hs,hds,ht,hz,hl,hu⟩ := packed_columns hp hd hb hk
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_smul] at hu
  exact ⟨s,T,Z,hs,hds,by rwa [mask_rank],hz,sub_eq_zero.mp (le_antisymm hu hl)⟩

end BoundaryDomains.Bounds.Capacity
