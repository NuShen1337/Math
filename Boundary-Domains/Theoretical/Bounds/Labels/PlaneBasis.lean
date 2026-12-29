import Statement.Bounds.Anchors.CodeData
import Theoretical.Bounds.Anchors.SpanSplit

/-! # A scaled regular simplex gives an actual basis of differences -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

variable {c : V → Fin χ} {a : Fin (B+1) → Space B} {t : V → Bool → Space B}

theorem Labels.independent (h : Labels c u a t) (hα : 0 < α) :
    LinearIndependent ℝ (fun i : Fin B => α • a i.succ - α • a 0) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have he := congrArg (fun x => ⟪a i.succ,x⟫_ℝ) hg
  simp only [inner_sum,real_inner_smul_right,inner_sub_right,inner_zero_right] at he
  rw [sum_eq_single i] at he
  · rw [real_inner_self_eq_norm_sq,h.unit,h.simplex _ _ (Fin.succ_ne_zero i),one_pow,
      mul_one] at he
    have hp : 0 < α - α * (-1 / (B:ℝ)) :=
      sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hα.le
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))) hα)
    exact (mul_eq_zero.mp he).resolve_right hp.ne'
  · intro j _ hj
    rw [h.simplex _ _ (by exact fun he => hj (Fin.succ_injective _ he.symm)),
      h.simplex _ _ (Fin.succ_ne_zero i),sub_self,mul_zero]
  simp

theorem Labels.basis (h : Labels c u a t) (hα : 0 < α) :
    ∃ D : Module.Basis (Fin B) ℝ (Space B),
      ∀ i, D i = α • a i.succ - α • a 0 := by
  let : Nonempty (Fin B) := ⟨⟨0,h.dimension⟩⟩
  have he : Fintype.card (Fin B) = finrank ℝ (Space B) := by
    rw [Fintype.card_fin,plane_dimension]
  refine ⟨basisOfLinearIndependentOfCardEqFinrank (h.independent hα) he,fun i => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]

end BoundaryDomains.Bounds.Anchor
