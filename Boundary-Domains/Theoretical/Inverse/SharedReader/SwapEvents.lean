import Theoretical.Inverse.SharedReader.CrossCorner

/-! # The middle sign interchanges the designated two axes -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}

variable {g : Board R} {K : R}

theorem Panel.flip_first [Algebra ℂ R] (h : Panel D δ K g) :
    D.Close (42*δ) (middle g * pick (g .r₁) .fst false)
      (pick (g .r₁) .fst true * middle g) := by
  apply Scale.Close.half
  rw [← mul_add,← add_mul,← two_smul ℕ,← two_smul ℕ,twice_pick,twice_pick]
  simp only [signed,↓reduceIte,mul_add,add_mul,neg_mul]
  exact (h.change_mass.add h.anti).weak (by linarith)

theorem Panel.same_second [Algebra ℂ R] (h : Panel D δ K g) :
    D.Close (10*δ) (middle g * pick (g .r₁) .snd false)
      (pick (g .r₁) .snd false * middle g) := by
  apply Scale.Close.half
  rw [← mul_add,← add_mul,← two_smul ℕ,twice_pick]
  simp only [signed,mul_add,add_mul]
  exact (h.change_mass.add h.comm).weak (by linarith)

theorem Panel.swap [Algebra ℂ R] (h : Panel D δ K g) :
    D.Close (52*δ) (middle g * first g) (second g * middle g) := by
  have hr := (h.rows .r₁).family
  have hu := h.flip_first.right (pick (g .r₁) .snd false)
  rw [mul_assoc,mul_assoc] at hu
  have hv := hu.trans (h.same_second.left _)
  rw [hr.joint,← mul_assoc (pick _ .fst true),hr.joint] at hv
  exact hv.weak (by linarith)

theorem Panel.swap_back [Algebra ℂ R] (h : Panel D δ K g) :
    D.Close (52*δ) (middle g * second g) (first g * middle g) := by
  have hv := h.swap.adj.symm
  rw [star_mul,star_mul,h.middle_sa,show star (first g)=first g from sa ((h.rows .r₁).family.proj _),
    show star (second g)=second g from sa ((h.rows .r₁).family.proj _)] at hv
  exact hv

end BoundaryDomains.Free
