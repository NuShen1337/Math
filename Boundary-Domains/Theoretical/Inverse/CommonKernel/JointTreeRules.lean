import Theoretical.Inverse.CommonKernel.JointLayoutRules
import Theoretical.Inverse.Calibration.PathAssign

/-! # Evaluating any signed step on the chosen orientation -/

noncomputable section
namespace BoundaryDomains.Common

open scoped Classical

open Matrix Program Free

open scoped Matrix

variable {V J : Type} {d D : ℕ} {L : J → Expr V}

variable (S : Wiring L) (F : Location L → Square D) (M : Wire L → Square D)

theorem Wiring.root (a : Probe L) :
    (S.design.tree a).atAxis F M (anchor L) = F (anchor L) := by
  rw [← S.base a,Tree.at_root]

theorem Wiring.step (a : Probe L) {i : Location L} (hi : i ∈ keep a) (he : i ≠ anchor L) :
    (S.design.tree a).atAxis F M i =
      signed (!(bit a i)) (M (through a i)) *
      (S.design.tree a).atAxis F M (prev a i) := by
  rw [Tree.step _ _ _ (show i ∈ (S.design.tree a).keep by rw [S.nodes]; exact hi)
    (by rw [S.base]; exact he),Tree.move,S.parent,S.link,S.polarity,S.source,
    (routes a hi he).2.2.1,ite_eq_left rfl]

theorem Wiring.rear_join (p : Place L) :
    (S.design.tree (.inl p)).joinMap F M (rear p) =
      (M (front p) * F (anchor L)) * star (M (primary L none) * F (anchor L)) := by
  rw [Tree.joinMap,S.source,S.target]
  change (S.design.tree (.inl p)).atAxis F M (pos p) *
    star ((S.design.tree (.inl p)).atAxis F M (hub L)) = _
  rw [S.step F M _ (by simp [keep]) (by simp [pos,anchor]),
    S.step F M _ (i:=hub L) (by simp [keep]) (by simp [hub,anchor])]
  simp [bit,prev,through,pos,hub,signed,S.root]

theorem Wiring.path_join (t : Step L) :
    (S.design.tree (.inr (.inl t))).joinMap F M (path t) =
      (M (rear (toPlace t)) * (M (primary L (signal t)) * F (anchor L))) *
      star (M (front (fromPlace t)) * F (anchor L)) := by
  rw [Tree.joinMap,S.source,S.target]
  let a : Probe L := .inr (.inl t)
  change (S.design.tree a).atAxis F M (pos (toPlace t)) *
    star ((S.design.tree a).atAxis F M (pos (fromPlace t))) = _
  have hA (p : Place L) : pos p ≠ anchor L := by simp [pos,anchor]
  have hB (p : Place L) : pos p ≠ hub L := by simp [pos,hub]
  have h : pos (fromPlace t) ≠ pos (toPlace t) := fun e => ends_ne t (Sum.inr.inj e)
  have hi : hub L ∈ keep a := by simp [a,keep]
  have hj : hub L ≠ anchor L := by simp [hub,anchor]
  rw [S.step F M a (by simp [a,keep]) (hA (toPlace t)),
    S.step F M a (by simp [a,keep]) (hA (fromPlace t))]
  have hu := S.step F M a hi hj
  simp [a,bit,prev,through,hB,h,(hB (toPlace t)).symm,signed,S.root] at hu ⊢
  rw [hu]

end BoundaryDomains.Common
