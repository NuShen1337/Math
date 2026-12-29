import Theoretical.Inverse.Spectra.SpectralOrder
import Statement.Foundations.Experiments.Definitions

/-! # Unitary changes of coordinates in the ordered functional calculus -/

noncomputable section
namespace BoundaryDomains.Ordered

open Matrix Unitary
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d : ℕ} {A B P Q R : Square d} {U V : unitary (Square d)} {a b : Fin d → ℝ}

theorem permute (e : Equiv.Perm (Fin d)) (A : Square d) :
    ∃ W : unitary (Square d), A.submatrix e e = W.val * A * star W.val := by
  let P := (1 : Square d).submatrix e (Equiv.refl _)
  have he : star P = (1 : Square d).submatrix (Equiv.refl _) e := by
    simp only [P,star_eq_conjTranspose,conjTranspose_submatrix,conjTranspose_one]
  have hu : P ∈ unitary (Square d) := by
    rw [Unitary.mem_iff,he]
    simp only [P,submatrix_mul_equiv,Matrix.one_mul,submatrix_one_equiv,and_self]
  refine ⟨⟨P,hu⟩,?_⟩
  change _ = P * A * star P
  rw [he,show P = (1 : Square d).submatrix e (Equiv.refl _) from rfl,
    one_submatrix_mul,mul_submatrix_one]
  simp

theorem form_change (W : unitary (Square d)) (U : unitary (Square d))
    (a : Fin d → ℝ) :
    W.val * form U a * star W.val = form (W*U) a := by
  rw [form,form,conjStarAlgAut_apply,conjStarAlgAut_apply]
  simp only [Submonoid.coe_mul,star_mul,Matrix.mul_assoc]

theorem pair_identity :
    diagonalPair ((1 : Square d), (1 : Square d)) = 1 := by
  change reindex finSumFinEquiv finSumFinEquiv (fromBlocks _ _ _ _) = _
  rw [fromBlocks_one,reindex_apply,submatrix_one_equiv]

theorem pair_unitary (U V : unitary (Square d)) :
    diagonalPair (U.val,V.val) ∈ unitary (Square (d+d)) := by
  rw [Unitary.mem_iff,← map_star,← map_mul,← map_mul]
  change diagonalPair (star U.val * U.val, star V.val * V.val) = 1 ∧
    diagonalPair (U.val * star U.val, V.val * star V.val) = 1
  rw [U.property.1,V.property.1,U.property.2,V.property.2,pair_identity]
  exact ⟨rfl,rfl⟩

theorem pair_diag (a b : Fin d → ℝ) (s : Fin (d+d) → ℝ)
    (e : Fin d ⊕ Fin d ≃ Fin (d+d))
    (h₁ : ∀ i, s (e (.inl i)) = a i) (h₂ : ∀ i, s (e (.inr i)) = b i) :
    ∃ W : unitary (Square (d+d)),
      diagonalPair (diagonal (fun i => (a (index d i) : ℂ)),
        diagonal (fun i => (b (index d i) : ℂ))) = form W s := by
  let p := finSumFinEquiv.symm.trans ((Equiv.sumCongr (index d) (index d)).trans
    (e.trans (index (d+d)).symm))
  obtain ⟨W,hw⟩ := permute p (diagonal fun i => (s (index (d+d) i) : ℂ))
  refine ⟨W,?_⟩
  rw [form,conjStarAlgAut_apply,← hw,submatrix_diagonal_equiv]
  ext i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  change fromBlocks (diagonal _) 0 0 (diagonal _)
    (finSumFinEquiv.symm _) (finSumFinEquiv.symm _) = _
  cases i <;> cases j <;>
    simp [diagonal_apply,p,h₁,h₂, -finSumFinEquiv_apply_left,-finSumFinEquiv_apply_right]

theorem pair_form (s : Fin (d+d) → ℝ) (e : Fin d ⊕ Fin d ≃ Fin (d+d))
    (h₁ : ∀ i, s (e (.inl i)) = a i) (h₂ : ∀ i, s (e (.inr i)) = b i)
    (ha : A = form U a) (hb : B = form V b) :
    ∃ W : unitary (Square (d+d)), diagonalPair (A,B) = form W s := by
  obtain ⟨W,hw⟩ := pair_diag a b s e h₁ h₂
  let T : unitary (Square (d+d)) := ⟨_,pair_unitary U V⟩
  refine ⟨T*W,?_⟩
  rw [← form_change,← hw,ha,hb,form,form,conjStarAlgAut_apply,conjStarAlgAut_apply]
  change _ = diagonalPair (U.val,V.val) * _ * star (diagonalPair (U.val,V.val))
  rw [← map_star,← map_mul,← map_mul]
  rfl

end BoundaryDomains.Ordered
