import Statement.Bounds.LocalIndex.SmithData

/-! # Extracting and transporting the nonzero diagonal -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical

variable {d r p n : ℕ} {R S : Type} [CommRing R] [CommRing S]
variable {A : Block ℤ d d} {T : Block ℚ d d}

theorem diagonal_extract {M : Block R d d} (D : Factors M r) :
    D.read * M * D.put = diagonal D.pivot := by
  conv_lhs => lhs; rhs; rw [← D.recover]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,D.left_inv,Matrix.one_mul,
    Matrix.mul_assoc,D.right_inv,Matrix.mul_one]

theorem map_diag (φ : R →+* S) (a : Fin r → R) :
    (diagonal a).map φ = diagonal (fun i => φ (a i)) := by
  ext i j
  by_cases he : i = j <;> simp [he]

theorem transfer {M : Block R d d} (D : Factors M r) (φ : R →+* S) (hi : Function.Injective φ) :
    ∃ E : Factors (M.map φ) r, E.pivot = (fun i => φ (D.pivot i)) ∧ E.right = D.right.map φ := by
  have hone : (1 : Block R r r).map φ = 1 := by
    ext i j
    by_cases he : i = j <;> simp [Matrix.one_apply,he]
  refine ⟨⟨D.left.map φ,D.right.map φ,D.read.map φ,D.put.map φ,fun i => φ (D.pivot i),
    fun i => ?_,?_,?_,?_⟩,rfl,rfl⟩
  · exact fun he => D.nonzero i (hi (he.trans (map_zero φ).symm))
  · rw [← Matrix.map_mul,D.left_inv,hone]
  · rw [← Matrix.map_mul,D.right_inv,hone]
  · rw [← map_diag,← Matrix.map_mul,← Matrix.map_mul,D.recover]

theorem factor_rank {K : Type} [CommRing K] [IsDomain K] {M : Block K d d}
    (D : Factors M r) : M.rank = r := by
  have h : (diagonal D.pivot).rank = r := by
    rw [rank_of_det_ne_zero, Fintype.card_fin]
    rw [det_diagonal]
    exact prod_ne_zero_iff.mpr (fun i _ => D.nonzero i)
  apply le_antisymm
  · have he := D.recover
    have h₁ := rank_mul_le_right D.left (diagonal D.pivot)
    have h₂ := rank_mul_le_left (D.left * diagonal D.pivot) D.right
    rw [he] at h₂
    exact h₂.trans (h₁.trans_eq h)
  · have h₁ := rank_mul_le_left (D.read * M) D.put
    rw [diagonal_extract,h] at h₁
    exact h₁.trans (rank_mul_le_right _ _)

end BoundaryDomains.Bounds.LocalIndex
