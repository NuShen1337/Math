import Theoretical.Inverse.CommonKernel.FourReading
import Theoretical.Inverse.CommonKernel.DirectSumFrames
import Theoretical.Inverse.CommonKernel.GaugeReadout

/-! # Recovering all calibrated reader maps from the ideal frame -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

variable [Fintype V] [Fintype J] {F : Location L → Square D} {M : Wire L → Square D}
  {δ : Scale (Square D)}

theorem recover_readers (S : Wiring L) (hδ : δ.tr = matrixTr D)
    (he : D = Fintype.card (Location L) * d) (hf : Balanced δ F)
    (hm : S.design.frame.Maps F M) (ha : S.design.Agreement S.design.levels F M) :
    ∃ (C : Columns L D d) (X : Table V d), Feasible .complex X ∧ C.axis = F ∧ M = C.reader X := by
  obtain ⟨C,rfl,hc⟩ := coordinates_exists S hδ he hf hm
  obtain ⟨hx,hv⟩ := C.decode_main S hm
  let X := C.extract M
  have h₁ (v : Option V) : M (primary L v) = C.bridge (anchor L) (hub L) (original X v) := by
    cases v with
    | none => exact hc (hub L) (by simp [hub,anchor])
    | some v => exact hv v
  have h₂ (p : Place L) : M (front p) = C.transport (anchor L) (pos p) :=
    hc (pos p) (by simp [pos,anchor])
  have h₃ (p : Place L) : M (rear p) = C.transport (hub L) (pos p) :=
    ((S.pinned.mp ha) (.inl p) (rear p) rfl).trans (C.rear_read S (h₁ none) h₂ p)
  refine ⟨C,X,hx,rfl,?_⟩
  funext r
  rcases r with v|(_|(p|(p|t)))
  · exact h₁ v
  · exact hc (spare L) (by simp [spare,anchor])
  · exact h₂ p
  · exact h₃ p
  · exact ((S.pinned.mp ha) (.inr (.inl t)) (path t) rfl).trans
      (C.path_read S h₁ h₂ h₃ t)

end BoundaryDomains.Common
