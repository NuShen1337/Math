import Theoretical.Bounds.LocalRing.FiniteResidues

/-! # Closed products and compactness at a fixed real order -/

noncomputable section
namespace BoundaryDomains.Bounds.Congruence

open Matrix Finset Filter Topology
open scoped Classical Matrix

variable {s p m k : ℕ} {A B : Matrix (Fin s) (Fin s) ℝ}
  {e w x y : Fin s → ℝ} {a b t : ℝ}

theorem transpose_pair (A : Mat s) (x y : Fin s → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec,mulVec_transpose]

theorem preserve (h : Aᵀ*A = 1) (x y : Fin s → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by
  rw [transpose_pair,mulVec_mulVec,h,one_mulVec]

theorem closed_rotation (ha : A ∈ closure (level p m s)) : rotation A := by
  have h : IsClosed {M : Mat s | Mᵀ*M = 1 ∧ M.det = 1} :=
    (isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const).inter
      (isClosed_eq continuous_id.matrix_det continuous_const)
  exact closure_minimal (fun M hM => hM.1) h ha

theorem closed_identity (p m s : ℕ) : (1 : Mat s) ∈ closure (level p m s) := by
  exact subset_closure (identity_level p m s)

theorem closed_mul (ha : A ∈ closure (level p m s)) (hb : B ∈ closure (level p m s)) :
    A*B ∈ closure (level p m s) := by
  have h : (A,B) ∈ closure (level p m s ×ˢ level p m s) := by
    rw [closure_prod_eq]
    exact ⟨ha,hb⟩
  exact map_mem_closure (f:=fun z : Mat s × Mat s => z.1*z.2) (continuous_fst.matrix_mul continuous_snd) h
    (fun _ hM => level_mul hM.1 hM.2)

theorem closed_transpose (ha : A ∈ closure (level p m s)) :
    Aᵀ ∈ closure (level p m s) := by
  exact map_mem_closure continuous_id.matrix_transpose ha (fun _ h => level_transpose h)

theorem entry_bound (ha : Aᵀ*A = 1) (i j : Fin s) : |A i j| ≤ 1 := by
  have h : ∑ t, (A t j)^2 = 1 := by
    simpa only [mul_apply,transpose_apply,← sq,one_apply_eq] using congrArg (fun T => T j j) ha
  have hh : (A i j)^2 ≤ 1 :=
    (single_le_sum (f:=fun t => (A t j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans_eq h
  exact (abs_le.mpr (by constructor <;> nlinarith))

theorem compact_level (p m s : ℕ) : IsCompact (closure (level p m s)) := by
  let V := Fin s → Fin s → ℝ
  let F : V → Mat s := Matrix.of
  have hf : Continuous F :=
    continuous_matrix (fun i j => (continuous_apply j).comp (continuous_apply i))
  have hk : IsCompact (F '' Set.Icc (-(1:V)) 1) := isCompact_Icc.image hf
  apply hk.of_isClosed_subset isClosed_closure
  intro A ha
  have h (i j) := abs_le.mp (entry_bound (closed_rotation ha).1 i j)
  exact ⟨fun i j => A i j,⟨fun i j => (h i j).1,fun i j => (h i j).2⟩,rfl⟩

end BoundaryDomains.Bounds.Congruence
