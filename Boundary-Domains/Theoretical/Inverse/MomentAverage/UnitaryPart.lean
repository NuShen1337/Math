import Mathlib.Analysis.CStarAlgebra.Unitary.Span

/-! # Real parts of unitaries in an abstract finite factor -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

open scoped CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R] {τ : R → ℂ} {A B P Q X Y V W : R} {m n : ℕ}

theorem unitary_realizer (h : IsSelfAdjoint X) {ε : ℚ}
    (he : 0 < ε) (hb : ‖X‖ ≤ (ε:ℝ)) :
    ∃ V ∈ unitary R, X = ((ε:ℂ)/2) • (V + star V) := by
  have he' : 0 < (ε:ℝ) := by exact_mod_cast he
  let A := (ε:ℝ)⁻¹ • X
  have ha : IsSelfAdjoint A := IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) h
  have hn : ‖A‖ ≤ 1 := by
    unfold A
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (ε:ℝ)⁻¹),
      inv_mul_le_iff₀ he',mul_one]
    exact hb
  let B := CFC.sqrt (1 - A^2)
  have hg : star B = B := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  refine ⟨_,IsSelfAdjoint.self_add_I_smul_cfcSqrt_sub_sq_mem_unitary A ha hn,?_⟩
  have hs : A + Complex.I • B + star (A + Complex.I • B) = A + A := by
    rw [star_add,ha.star_eq,star_smul,hg,Complex.star_def,Complex.conj_I,neg_smul]
    abel
  rw [hs,← two_smul ℂ A,smul_smul,div_mul_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0),
    ← Complex.ofReal_ratCast ε,Complex.coe_smul]
  exact (smul_inv_smul₀ he'.ne' X).symm

end BoundaryDomains.Tracial
