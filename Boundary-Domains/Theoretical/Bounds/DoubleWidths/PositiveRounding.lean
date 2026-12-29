import Theoretical.Bounds.DoubleWidths.ExactBits
import Theoretical.Bounds.SpectralBounds.PositiveCut

/-! # A rational diagonal correction gives positive definiteness -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix RealBlocks Reduction
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n : ℕ} {t a : ℝ} {H B L : Square n} {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

theorem regular_positive (h : H.PosSemidef) (hl : L.IsHermitian)
    (ha : 0 < a) (he : ‖H-L‖ < a/2) : (regular a L).PosDef := by
  have hdiff : IsSelfAdjoint (H-L) := (show IsSelfAdjoint H from h.isHermitian).sub hl
  have hn : H-L ≤ (a/2) • (1:Square n) := by
    refine (IsSelfAdjoint.le_algebraMap_norm_self _ hdiff).trans ?_
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_le_smul_of_nonneg_right he.le zero_le_one
  have hz := nonneg_iff_posSemidef.mp (h.nonneg.trans (sub_le_iff_le_add.mp hn))
  have hp : ((a/2) • (1:Square n)).PosDef := PosDef.one.smul (half_pos ha)
  have ht := hp.add_posSemidef hz
  rw [← add_assoc,← add_smul,add_halves,add_comm] at ht
  exact ht.smul (show 0 < (1+a)⁻¹ by positivity)

theorem regular_rational {q : ℚ} (h : ∀ i j, Coeff.rational.admits (L i j)) (i j) :
    Coeff.rational.admits (regular (q:ℝ) L i j) := by
  obtain ⟨c,hc⟩ := h i j
  refine ⟨(1+q)⁻¹*(c+q*(if i = j then 1 else 0)),?_⟩
  simp only [regular,Matrix.smul_apply,Matrix.add_apply,hc,Complex.real_smul,Matrix.one_apply]
  by_cases g : i = j <;> simp [g]

end BoundaryDomains.Bounds.Spectral
