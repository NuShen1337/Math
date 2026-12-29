import Theoretical.Inverse.CommonKernel.JointContactRead
import Theoretical.Inverse.CommonKernel.FrameRecovery
import Theoretical.Inverse.ProjectionRanges.TerminalRange

/-! # Reading the same root and the same tuple at every equation -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

variable [Fintype V] [Fintype J] {δ : Scale (Square D)}

theorem Wiring.read (S : Wiring L) (hδ : δ.tr = matrixTr D)
    (he : D = Fintype.card (Location L) * d)
    {Z : Labeling L → Square D} (hZ : S.design.Ideal δ Z) :
    ∃ (C : Columns L D d) (X : Table V d), Feasible .complex X ∧
      ∀ T : Square D, (terminal L).contactsOK S.design Z (fun _ => T) ↔
        ∃ K : Block ℂ d D, T = C.lift X * K ∧ ∀ j, eval X (L j) * K = 0 := by
  obtain ⟨M,hm,ha,ht⟩ := hZ.core
  obtain ⟨C,X,hx,hc,rfl⟩ := recover_readers S hδ he hm.axes hm.maps ha
  have hs : socket (main Z) = S.design.frame.outputAt C.axis (C.reader X) := by
    rw [hc]
    exact funext fun i => funext fun b => hm.graphs i b
  refine ⟨C,X,hx,C.contacts S hx hc.symm hs ?_⟩
  intro a
  rw [hc,ht]

theorem Wiring.terminal_ranges (S : Wiring L) (hδ : δ.tr = matrixTr D)
    (he : D = Fintype.card (Location L) * d)
    {Z : Labeling L → Square D} (hZ : S.design.Ideal δ Z) :
    ∃ (C : Columns L D d) (X : Table V d), Feasible .complex X ∧
      Function.Injective (C.lift X).mulVec ∧
      (C.lift X)ᴴ * C.lift X = (Fintype.card (Place L):ℂ) • (1:Square d) ∧
      (∀ T : Square D, IsProjection T → (terminal L).contactsOK S.design Z (fun _ => T) →
        ∃ P : Square d, IsProjection P ∧ (∀ j, eval X (L j) * P = 0) ∧ P.rank = T.rank ∧
          ∀ x, T *ᵥ x = x ↔ ∃ y, P *ᵥ y = y ∧ C.lift X *ᵥ y = x) ∧
      (∀ P : Square d, IsProjection P → (∀ j, eval X (L j) * P = 0) →
        ∃ T : Square D, IsProjection T ∧ (terminal L).contactsOK S.design Z (fun _ => T) ∧
          T.rank = P.rank ∧ ∀ x, T *ᵥ x = x ↔ ∃ y, P *ᵥ y = y ∧ C.lift X *ᵥ y = x) := by
  obtain ⟨C,X,hx,hc⟩ := S.read hδ he hZ
  have hn : 0 < Fintype.card (Place L) := Fintype.card_pos
  refine ⟨C,X,hx,C.lift_injective X,C.lift_length hx,?_,?_⟩
  · intro T ht ho
    obtain ⟨K,hk,h⟩ := (hc T).mp ho
    obtain ⟨P,hp,hr,hu,hv⟩ := project_from_terminal_range hn (C.lift_length hx) ht hk
    exact ⟨P,hp,fun j => hu _ (h j),hr,hv⟩
  · intro P hp h
    obtain ⟨T,ht,hr,hu,K,hk,hv⟩ := terminal_from_project_range hn (C.lift_length hx) hp
    exact ⟨T,ht,(hc T).mpr ⟨K,hk,fun j => hv _ (h j)⟩,hr,hu⟩

end BoundaryDomains.Common
