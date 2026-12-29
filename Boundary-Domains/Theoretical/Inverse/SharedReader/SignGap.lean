import Theoretical.Inverse.SharedReader.EventGap

/-! # All nine sign changes have the same error bound -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}

variable {g : Board R} {K : R}

theorem Panel.change (h : Panel D δ K g) (k : Contact) (hk : k ∈ contacts) (s : Bool) :
    D.Close (δ+δ) (pick (g k.row) k.left s) (pick (g k.column) k.right s) := by
  apply (h.rows _).change (h.rows _) h.corner _ s
  intro b
  rw [pick,pick,add_mul,mul_add,mul_add,h.linked k hk,h.linked k hk,h.linked k hk,
    h.linked k hk,add_zero,add_zero]

theorem Panel.switch (h : Panel D δ K g) (k : Contact) (hk : k ∈ contacts) :
    D.Close (4*δ) (mark (g k.row) k.left) (mark (g k.column) k.right) :=
  ((h.change k hk false).sub (h.change k hk true)).weak (by linarith)

end BoundaryDomains.Free
