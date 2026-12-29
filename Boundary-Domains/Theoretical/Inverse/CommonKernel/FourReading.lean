import Theoretical.Inverse.CommonKernel.JointTreeRules
import Theoretical.Inverse.CommonKernel.AxisCoordinates

/-! # Reading the triangle and the four-coordinate copy in the reference gauge -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

variable [Fintype J] (C : Columns L D d)

theorem Columns.rear_read (S : Wiring L) {M : Wire L → Square D}
    (hb : M (primary L none) = C.transport (anchor L) (hub L))
    (hf : ∀ p, M (front p) = C.transport (anchor L) (pos p)) (p : Place L) :
    (S.design.tree (.inl p)).joinMap C.axis M (rear p) = C.transport (hub L) (pos p) := by
  rw [S.rear_join,hb,hf,← C.to_axis]
  unfold transport
  simp only [compose,adjoint,Matrix.mul_one,star_one]

theorem Columns.path_read (S : Wiring L) {M : Wire L → Square D} {X : Table V d}
    (ha : ∀ v, M (primary L v) = C.bridge (anchor L) (hub L) (original X v))
    (hf : ∀ p, M (front p) = C.transport (anchor L) (pos p))
    (hr : ∀ p, M (rear p) = C.transport (hub L) (pos p)) (t : Step L) :
    (S.design.tree (.inr (.inl t))).joinMap C.axis M (path t) =
      C.bridge (pos (fromPlace t)) (pos (toPlace t)) (original X (signal t)) := by
  rw [S.path_join,ha,hf,hr,← C.to_axis]
  unfold transport
  rw [compose,compose,compose,adjoint,star_mul,star_one,compose,Matrix.mul_one,
    Matrix.one_mul,Matrix.mul_one,Matrix.mul_one]

theorem Columns.reader_pins [Fintype V] (S : Wiring L) (X : Table V d) :
    S.design.Agreement S.design.levels C.axis (C.reader X) := by
  apply (S.pinned).mpr
  rintro (p|(t|j)) r h
  · cases h
    exact (C.rear_read S (M:=C.reader X) rfl (fun _ => rfl) p).symm
  · cases h
    exact (C.path_read S (M:=C.reader X) (X:=X) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) t).symm
  · cases h

end BoundaryDomains.Common
