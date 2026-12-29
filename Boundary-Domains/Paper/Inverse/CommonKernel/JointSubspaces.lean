import Paper.Inverse.CommonKernel.JointReader
import Theoretical.Inverse.CommonKernel.CommonSubspace

/-! # Every admissible terminal range is the image of a subspace of the common kernel -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

variable [Fintype V] [Fintype J] {δ : Scale (Square D)}

theorem Wiring.joint_subspaces (S : Wiring L) (hδ : δ.tr = matrixTr D)
    (he : D = Fintype.card (Location L) * d)
    {Z : Labeling L → Square D} (hZ : S.design.Ideal δ Z) :
    ∃ (C : Columns L D d) (X : Table V d), Feasible .complex X ∧
      Function.Injective (C.lift X).mulVec ∧
      (C.lift X)ᴴ * C.lift X = (Fintype.card (Place L):ℂ) • (1:Square d) ∧
      ∀ W : Submodule ℂ (Fin D → ℂ),
      (∃ T : Square D, IsProjection T ∧ (terminal L).contactsOK S.design Z (fun _ => T) ∧
        T.mulVecLin.range = W) ↔
      ∃ U : Submodule ℂ (Fin d → ℂ), U ≤ jointKernel L X ∧
        Submodule.map (C.lift X).mulVecLin U = W := by
  obtain ⟨C,X,hx,hi,hl,hr,hw⟩ := S.terminal_ranges hδ he hZ
  refine ⟨C,X,hx,hi,hl,fun W => ?_⟩
  constructor
  · rintro ⟨T,ht,ho,rfl⟩
    obtain ⟨P,hp,hk,_,h⟩ := hr T ht ho
    exact ⟨_,(in_joint X L P).mpr hk,(range_image hp ht h).symm⟩
  · rintro ⟨U,hu,rfl⟩
    obtain ⟨P,hp,rfl⟩ := projection_onto U
    obtain ⟨T,ht,ho,_,h⟩ := hw P hp ((in_joint X L P).mp hu)
    exact ⟨T,ht,ho,range_image hp ht h⟩

end BoundaryDomains.Common
