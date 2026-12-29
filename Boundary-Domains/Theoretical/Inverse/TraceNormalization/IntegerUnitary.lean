import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Theoretical.Inverse.FactorNorm.ActionOrder

/-! # A four-unitary decomposition with rational coefficients -/

noncomputable section
namespace BoundaryDomains.RankRing

open Tracial Filter Topology
open scoped Classical ComplexOrder ComplexStarModule CStarAlgebra

variable {R : Type} [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
variable {τ : R → ℂ} {A B P Q : R}

omit [PartialOrder R] [StarOrderedRing R] in
theorem rotate_unitary (v : unitary R) : Complex.I • (v:R) ∈ unitary R := by
  constructor
  · rw [star_smul,Complex.star_def,Complex.conj_I,smul_mul_assoc,mul_smul_comm,smul_smul,
      neg_mul,Complex.I_mul_I,neg_neg,one_smul,v.property.1]
  · rw [star_smul,Complex.star_def,Complex.conj_I,smul_mul_assoc,mul_smul_comm,smul_smul,
      mul_neg,Complex.I_mul_I,neg_neg,one_smul,v.property.2]

theorem rational_unitaries (x : R) :
    ∃ (q : ℚ) (u v : R), u ∈ unitary R ∧ v ∈ unitary R ∧
      x = algebraMap ℂ R (q:ℂ) * (u + star u + v - star v) := by
  obtain ⟨b,hb⟩ := exists_nat_gt ‖x‖
  have hpos : 0 < (b:ℝ) := (norm_nonneg _).trans_lt hb
  let y := (b:ℝ)⁻¹ • x
  have hy : ‖y‖ ≤ 1 := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_le_iff₀ hpos,mul_one]
    exact hb.le
  let u := selfAdjoint.unitarySelfAddISMul (ℜ y) ((realPart.norm_le y).trans hy)
  let v := selfAdjoint.unitarySelfAddISMul (ℑ y) ((imaginaryPart.norm_le y).trans hy)
  have he : (2⁻¹:ℝ) • ((u:R) + star (u:R) + Complex.I • ((v:R) + star (v:R))) = y := by
    rw [smul_add,smul_comm _ Complex.I,← realPart_apply_coe,← realPart_apply_coe]
    simp only [u,v,selfAdjoint.realPart_unitarySelfAddISMul,realPart_add_I_smul_imaginaryPart]
  refine ⟨(b:ℚ)/2,u,Complex.I • (v:R),u.property,rotate_unitary v,?_⟩
  rw [star_smul,Complex.star_def,Complex.conj_I,neg_smul,sub_neg_eq_add,add_assoc
    ((u:R) + star (u:R)),← smul_add,← Algebra.smul_def]
  have hc : (((b:ℚ)/2:ℚ):ℂ) = (((b:ℝ) * 2⁻¹:ℝ):ℂ) := by
    push_cast
    rw [div_eq_mul_inv]
  rw [hc,Complex.coe_smul,mul_smul,he,show y = (b:ℝ)⁻¹ • x from rfl,
    smul_inv_smul₀ hpos.ne']

end BoundaryDomains.RankRing
