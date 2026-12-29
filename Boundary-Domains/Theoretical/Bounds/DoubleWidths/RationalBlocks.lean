import Theoretical.Bounds.DoubleWidths.DoubleTrace
import Theoretical.Bounds.DoubleWidths.ScaledRank

/-! # Correcting the diagonal while preserving the prescribed blocks -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix RealBlocks Reduction
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n : ℕ} {t a : ℝ} {H B L : Square n} {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

theorem regular_identity (ha : 0 < a)
    (hz : ∀ i j, H i j = 0 → L i j = 0) (ho : ∀ i j, H i j = 1 → L i j = 1)
    (v : V) (hi : block ℂ e v v H = 1) : block ℂ e v v (regular a L) = 1 := by
  ext i j
  have he : H (e ⟨v,i⟩) (e ⟨v,j⟩) = if i = j then 1 else 0 :=
    (congrFun (congrFun hi i) j).trans Matrix.one_apply
  change regular a L (e ⟨v,i⟩) (e ⟨v,j⟩) = _
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl] at he
    have h₁ := ho _ _ he
    have h₂ : 1 + (a:ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1:ℝ)+a ≠ 0)
    simp only [regular,Matrix.smul_apply,Matrix.add_apply,h₁,Matrix.one_apply_eq,
      Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_one,mul_one]
    exact inv_mul_cancel₀ h₂
  · rw [ite_eq_right h] at he
    simp [regular,hz _ _ he,h]

theorem regular_zero (hz : ∀ i j, H i j = 0 → L i j = 0)
    {v u : V} (h : v ≠ u) (ho : block ℂ e v u H = 0) :
    block ℂ e v u (regular a L) = 0 := by
  ext i j
  have he : H (e ⟨v,i⟩) (e ⟨u,j⟩) = 0 := congrFun (congrFun ho i) j
  change regular a L (e ⟨v,i⟩) (e ⟨u,j⟩) = 0
  simp [regular,hz _ _ he,h]

end BoundaryDomains.Bounds.Spectral
