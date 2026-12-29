import Statement.Bounds.DoubleWidths.DoubleCoordinates
import Theoretical.Bounds.SpectralBounds.GramCoordinates
import Theoretical.Foundations.Coefficients.Realification

/-! # Realification of the identity and zero blocks -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix RealBlocks Reduction
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
  {n : ℕ} {t a : ℝ} {H B L : Square n} {r : V → ℕ} {e : (Σ v, Fin (r v)) ≃ Fin n}

theorem label_left (v : V) (i : Fin (r v)) :
    doubleLabels e ⟨v,finSumFinEquiv (Sum.inl i)⟩ = finSumFinEquiv (Sum.inl (e ⟨v,i⟩)) := by
  simp only [doubleLabels,Equiv.trans_apply,Equiv.sigmaCongrRight_apply,Equiv.symm_apply_apply]
  rfl

theorem label_right (v : V) (i : Fin (r v)) :
    doubleLabels e ⟨v,finSumFinEquiv (Sum.inr i)⟩ = finSumFinEquiv (Sum.inr (e ⟨v,i⟩)) := by
  simp only [doubleLabels,Equiv.trans_apply,Equiv.sigmaCongrRight_apply,Equiv.symm_apply_apply]
  rfl

theorem split_real (i j : Fin n ⊕ Fin n) :
    realify H (finSumFinEquiv i) (finSumFinEquiv j) = doubled H i j := by
  change doubled H (finSumFinEquiv.symm (finSumFinEquiv i))
    (finSumFinEquiv.symm (finSumFinEquiv j)) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem doubled_identity (v : V) (h : block ℂ e v v H = 1) :
    block ℂ (doubleLabels e) v v (realify H) = 1 := by
  have he (i j) : H (e ⟨v,i⟩) (e ⟨v,j⟩) = if i = j then 1 else 0 :=
    (congrFun (congrFun h i) j).trans Matrix.one_apply
  ext i j
  change realify H (doubleLabels e ⟨v,i⟩) (doubleLabels e ⟨v,j⟩) = _
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp only [label_left,label_right,split_real,Matrix.one_apply,
    Equiv.apply_eq_iff_eq] <;> simp [doubled,rePart,imPart,he,apply_ite]

theorem doubled_zero (v u : V) (h : block ℂ e v u H = 0) :
    block ℂ (doubleLabels e) v u (realify H) = 0 := by
  have he (i j) : H (e ⟨v,i⟩) (e ⟨u,j⟩) = 0 := congrFun (congrFun h i) j
  ext i j
  change realify H (doubleLabels e ⟨v,i⟩) (doubleLabels e ⟨u,j⟩) = 0
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp only [label_left,label_right,split_real] <;> simp [doubled,rePart,imPart,he]

end BoundaryDomains.Bounds.Spectral
