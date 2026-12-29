import Statement.Inverse.Cubic.ThreadGraph
import Theoretical.Inverse.Port.TubeIndex

/-! # A path between distinct attachments crosses at least r steps -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

variable [Fintype V]

theorem place_injective (hr : 0 < r) : Function.Injective (place (V:=V) r) := by
  intro i j h
  apply (Fintype.equivFin V).injective
  apply Fin.ext
  exact Nat.eq_of_mul_eq_mul_left hr (congrArg Fin.val h)

theorem slot_interval {i j : V} (h : (Fintype.equivFin V i).val < (Fintype.equivFin V j).val)
    (r : ℕ) : mark (evenSite (place r i)) + r ≤ mark (evenSite (place r j)) := by
  have hh := Nat.mul_le_mul_left r h
  rw [Nat.mul_succ] at hh
  simp only [mark,evenSite,place]
  omega

theorem slot_separation (h : x ≠ y)
    (p : (chain (span V r)).Walk (evenSite (place r x)) (evenSite (place r y))) :
    r ≤ p.length := by
  have ha := walk_change p
  have he : (Fintype.equivFin V x).val ≠ (Fintype.equivFin V y).val :=
    fun e => h ((Fintype.equivFin V).injective (Fin.ext e))
  rcases lt_or_gt_of_ne he with hl|hl
  · have hh := slot_interval hl r
    omega
  have hh := slot_interval hl r
  omega

end BoundaryDomains.Cubic
