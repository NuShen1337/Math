import Theoretical.Bounds.LengthSearch.FourToMany
import Statement.Bounds.LengthSearch.RationalTrials

/-! # A positive rational form in at least four variables represents every positive length -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix

variable {d n : ℕ} {M : Block ℚ d d} {a : ℚ}

theorem represent_length (meyer : MeyerDiagonal) (hd : 4 ≤ d)
    (hp : ∀ x : Fin d → ℚ, x ≠ 0 → 0 < formValue M x) (ha : 0 < a) :
    ∃ x : Fin d → ℚ, formValue M x = a := by
  let Q := M.toQuadraticForm'
  have he (x : Fin d → ℚ) : Q x = formValue M x := Matrix.toLinearMap₂'_apply' M x x
  obtain ⟨v,hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (QuadraticForm.associated_isSymm ℚ Q)
  have hn : 4 ≤ Module.finrank ℚ (Fin d → ℚ) := by simpa using hd
  have hq (i : Fin (Module.finrank ℚ (Fin d → ℚ))) : 0 < Q (v i) := by
    rw [he]
    exact hp _ (v.ne_zero i)
  obtain ⟨w,hw⟩ := diagonal_length meyer hn (fun i => Q (v i)) hq ha
  refine ⟨v.equivFun.symm w,?_⟩
  rw [← he]
  change Q.basisRepr v w = a
  rw [QuadraticMap.basisRepr_eq_of_iIsOrtho Q v hv,QuadraticMap.weightedSumSquares_apply]
  exact hw

end BoundaryDomains.Bounds.Bag
