import Theoretical.Bounds.CompleteSmith.SplitRows

/-! # Completing prescribed independent rows to a unimodular matrix -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical Matrix
variable {d r p n : ℕ} {A : Block ℤ r d} {B : Block ℤ d r} {T : Block ℚ d d}

theorem complete_rows (h : A*B = 1) (σ : Equiv.Perm (Fin r)) :
    ∃ (hr : r ≤ d) (U : (Block ℤ d d)ˣ),
      ∀ i j, U.val (Fin.castLE hr i) j = A (σ i) j := by
  obtain ⟨f,hf⟩ := split_surjection h
  let k := finrank ℤ A.mulVecLin.ker
  let b := (Module.finBasis ℤ A.mulVecLin.ker).equivFun
  let g := f.trans ((LinearEquiv.funCongrLeft ℤ ℤ σ).prodCongr b)
  let u := g.trans (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin k) ℤ ℤ).symm
  have hdim : r+k = d := by simpa [finrank_pi] using u.finrank_eq.symm
  let e : Fin r ⊕ Fin k ≃ Fin d := finSumFinEquiv.trans (finCongr hdim)
  let w := u.trans (LinearEquiv.funCongrLeft ℤ ℤ e.symm)
  have hr : r ≤ d := by omega
  let U : (Block ℤ d d)ˣ := ⟨LinearMap.toMatrix' w.toLinearMap,
    LinearMap.toMatrix' w.symm.toLinearMap,
    by rw [← LinearMap.toMatrix'_comp,LinearEquiv.comp_symm,LinearMap.toMatrix'_id],
    by rw [← LinearMap.toMatrix'_comp,LinearEquiv.symm_comp,LinearMap.toMatrix'_id]⟩
  refine ⟨hr,U,fun i j => ?_⟩
  change LinearMap.toMatrix' w.toLinearMap (Fin.castLE hr i) j = _
  rw [LinearMap.toMatrix'_apply]
  change u (Pi.single j 1) (e.symm (Fin.castLE hr i)) = _
  have hi : Fin.castLE hr i = e (.inl i) := by apply Fin.ext; rfl
  rw [hi,e.symm_apply_apply]
  change (f (Pi.single j 1)).1 (σ i) = _
  rw [hf,mulVec_single]
  simp

end BoundaryDomains.Bounds.LocalIndex
