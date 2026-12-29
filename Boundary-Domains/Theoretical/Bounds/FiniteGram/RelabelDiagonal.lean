import Statement.Bounds.FiniteGram.DiagonalCertificate

/-! # Number exactly the large diagonal entries first -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset Unitary
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}

theorem initial_card (hm : m ≤ n) :
    Fintype.card {i : Fin n // i.val < m} = m := by
  let e : {i : Fin n // i.val < m} ≃ Fin m := {
    toFun := fun i => ⟨i.val.val,i.property⟩
    invFun := fun i => ⟨⟨i.val,i.isLt.trans_le hm⟩,i.isLt⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,Fintype.card_fin]

theorem first_labels (s : Fin n → ℝ) (t : ℝ) (hm : m ≤ n) :
    (univ.filter fun i => t < s i).card = m ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i, i.val < m ↔ t < s (σ i) := by
  rw [← Fintype.card_subtype]
  constructor
  · intro hc
    let a : {i : Fin n // i.val < m} ≃ {i : Fin n // t < s i} :=
      Fintype.equivOfCardEq ((initial_card hm).trans hc.symm)
    exact ⟨a.extendSubtype,fun i => ⟨a.extendSubtype_mem i,fun h =>
      Classical.byContradiction fun hn => a.extendSubtype_not_mem i hn h⟩⟩
  · rintro ⟨σ,hσ⟩
    exact (Fintype.card_congr (σ.subtypeEquiv hσ)).symm.trans (initial_card hm)

end BoundaryDomains.Bounds.Spectral
