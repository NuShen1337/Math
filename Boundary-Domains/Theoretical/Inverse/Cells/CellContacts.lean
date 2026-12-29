import Theoretical.Inverse.Cells.CellSupports

/-! # The positive event and the corresponding involution agree across a cell -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {K R : Type} {D : Layout R K} {P : Table (Site R K) d} {a : Gauge.Allowance}
open Gauge

variable {W : Panels d} {H : Square d} {T : Question d}

theorem Related.positive (h : Related a W) {c : Contact} (hc : c ∈ contacts) :
    Near a 932 (event (active W c.row) c.left false)
      (event (active W c.column) c.right false) := by
  let P := event (active W c.row) c.left false
  let Q := event (active W c.column) c.right false
  have hr := h.resolution c.row
  have ht := h.resolution c.column
  have hl := (h.corners c.row c.column).left (hr.event_proj c.left false).norm_le_one
  have he := (h.corners c.row c.column).right (ht.event_proj c.right false).norm_le_one
  rw [hr.event_right,← ht.partition c.right,Matrix.mul_add] at hl
  rw [ht.event_left,← hr.partition c.left,Matrix.add_mul] at he
  have h₁ := (Near.refl a 0 (P*Q)).add (h.events hc false)
  have h₂ := (Near.refl a 0 (P*Q)).add (h.events hc true)
  rw [add_zero] at h₁ h₂
  exact ((hl.trans h₁).trans h₂.rev).trans he

theorem sign_positive (h : Resolution H T) (c : Cell) :
    sign T c = event T c false + event T c false - H := by
  rw [sign,← h.partition c]
  abel

theorem Related.change (h : Related a W) {c : Contact} (hc : c ∈ contacts) :
    Near a 2200 (sign (active W c.row) c.left) (sign (active W c.column) c.right) := by
  have he := h.positive hc
  rw [sign_positive (h.resolution _),sign_positive (h.resolution _)]
  exact ((he.add he).sub (h.corners _ _)).weak (by decide)

end BoundaryDomains.Compiler
