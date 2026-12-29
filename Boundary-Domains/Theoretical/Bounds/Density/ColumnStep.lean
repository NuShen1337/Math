import Theoretical.Bounds.Density.PairMirrors

/-! # Reduction to the identity one column at a time -/

noncomputable section
namespace BoundaryDomains.Bounds.Congruence

open Matrix Finset Filter Topology
open scoped Classical Matrix

variable {s p m k : ℕ} {A B : Matrix (Fin s) (Fin s) ℝ}
  {e w x y : Fin s → ℝ} {a b t : ℝ}

theorem align_column (ha : Aᵀ*A = 1) (i : Fin s) (hi : A *ᵥ basis i ≠ basis i) :
    ∃ x : Fin s → ℝ, x ⬝ᵥ x = 1 ∧ (mirror x*A)ᵀ*(mirror x*A) = 1 ∧
      (mirror x*A) *ᵥ basis i = basis i ∧
      ∀ j, A *ᵥ basis j = basis j → (mirror x*A) *ᵥ basis j = basis j := by
  let x := normal (A *ᵥ basis i-basis i)
  refine ⟨x,normal_unit (sub_ne_zero.mpr hi),?_,?_,?_⟩
  · rw [transpose_mul,mirror_symm,Matrix.mul_assoc,← Matrix.mul_assoc (mirror x),
      mirror_sq,one_mul,ha]
  · rw [← mulVec_mulVec]
    exact normal_switch ((preserve ha _ _).trans (basis_unit i)) (basis_unit i) hi
  intro j hj
  rw [← mulVec_mulVec,hj]
  apply mirror_fixed
  have he : (A *ᵥ basis i) ⬝ᵥ basis j = basis i ⬝ᵥ basis j := by
    simpa only [hj] using preserve ha (basis i) (basis j)
  rw [show x = normal (A *ᵥ basis i-basis i) from rfl,normal,
    smul_dotProduct,sub_dotProduct _ _ (basis j),he,sub_self,smul_zero]

theorem extend_columns (hp : p.Prime) (hm : 0 < m) (hs : 5 ≤ s) (v : Fin s)
    (S : Finset (Fin s)) (ha : Aᵀ*A = 1)
    (hf : ∀ i ∉ S, A *ᵥ basis i = basis i) :
    A ∈ closure (level p m s) ∨ mirror (basis v)*A ∈ closure (level p m s) := by
  induction S using Finset.induction_on generalizing A with
  | empty =>
    have he : A = 1 := Matrix.ext_of_mulVec_single (fun i => by
      rw [one_mulVec]; exact hf i (notMem_empty _))
    rw [he]
    exact Or.inl (closed_identity _ _ _)
  | @insert i S _ ih =>
    by_cases h : A *ᵥ basis i = basis i
    · apply ih ha
      intro j hj
      by_cases hji : j = i
      · rw [hji,h]
      exact hf j (by simp [hji,hj])
    obtain ⟨x,hx,hB,hi,hg⟩ := align_column ha i h
    have hf' (j) (hj : j ∉ S) : (mirror x*A) *ᵥ basis j = basis j := by
      by_cases hji : j = i
      · rw [hji,hi]
      exact hg j (hf j (by simp [hji,hj]))
    rcases ih hB hf' with H|H
    · have h' := closed_mul (axis_pair hp hm hs v hx) H
      rw [Matrix.mul_assoc,← Matrix.mul_assoc (mirror x),mirror_sq,one_mul] at h'
      exact Or.inr h'
    have h' := closed_mul (pair_axis hp hm hs v hx) H
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (mirror (basis v)),mirror_sq,one_mul,
      ← Matrix.mul_assoc,mirror_sq,one_mul] at h'
    exact Or.inl h'

theorem axis_det (i : Fin s) : (mirror (basis i)).det = -1 := by
  have he : mirror (basis i) = diagonal (fun j => if j = i then (-1 : ℝ) else 1) := by
    rw [mirror,basis_unit,div_one]
    ext j k
    simp only [Matrix.sub_apply,one_apply,Matrix.smul_apply,vecMulVec_apply,diagonal_apply,
      basis,Pi.single_apply,smul_eq_mul]
    split_ifs <;> norm_num <;> grind
  rw [he,det_diagonal]
  simp

end BoundaryDomains.Bounds.Congruence
