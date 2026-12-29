import Theoretical.Inverse.CommonKernel.JointTreeRules
import Theoretical.Inverse.CommonKernel.AxisCoordinates

/-! # A single full sign column on all final positions of an equation -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

variable [Fintype J] (C : Columns L D d)

theorem Columns.final_sign (S : Wiring L) (X : Table V d) (j : J) (c : Copy (L j)) :
    (S.design.tree (.inr (.inr j))).atAxis C.axis (C.reader X) (endAt L j c) =
      signed (minus c) (C.transport (anchor L) (endAt L j c)) := by
  let a : Probe L := .inr (.inr j)
  have hi : endAt L j c ∈ keep a := by
    rw [show a = Sum.inr (.inr j) from rfl,keep]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ c))
  have he : endAt L j c ≠ anchor L := by simp [endAt,pos,anchor]
  rw [S.step _ _ a hi he,show prev a (endAt L j c) = anchor L from rfl,S.root]
  have hm : C.reader X (through a (endAt L j c)) = C.transport (anchor L) (endAt L j c) := rfl
  have hb : bit a (endAt L j c) = !(minus c) := rfl
  rw [hm,hb,Bool.not_not,← C.to_axis]
  cases minus c <;> simp [signed,transport,compose]

theorem Columns.sign_column (S : Wiring L) (X : Table V d) (j : J) :
    (S.design.tree (.inr (.inr j))).column C.axis (C.reader X) =
      C.axis (anchor L) + ∑ c : Copy (L j),
        signed (minus c) (C.transport (anchor L) (endAt L j c)) := by
  have h : anchor L ∉ ends L j := by
    simp [ends,anchor,endAt,pos]
  rw [Tree.column,S.nodes,keep,Finset.sum_insert h,S.root,ends,
    Finset.sum_image (final_inj L j).injOn]
  simp only [C.final_sign]

end BoundaryDomains.Common
