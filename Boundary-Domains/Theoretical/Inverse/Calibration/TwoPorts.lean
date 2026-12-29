import Theoretical.Inverse.Cells.Movements

/-! # The two signs use the same positive event and the same involution -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {W : Panels d} {a : Allowance} {B C : Square d}

theorem near_flip (s : Bool) (h : Near a k B C) :
    Near a k (Reader.flip s B) (Reader.flip s C) := by
  cases s
  · exact h
  · exact h.neg

theorem Related.B_event (h : Related a W) :
    Near a 932 (event (active W .c₂) .fst false) (firstAxis W false + firstAxis W true) := by
  exact (h.positive (c := ⟨.r₁,.snd,.c₂,.fst⟩) (by simp [contacts])).rev

theorem Related.selected_eq (h : Related a W) (s : Bool) :
    selected W s = (2:ℂ)⁻¹ • (event (active W .c₂) .fst false +
      Reader.flip s (middle W * event (active W .c₂) .fst false)) := by
  have hc := h.resolution .c₂
  have he : (active W .c₂ (false,s)) = event (active W .c₂) .snd s *
      event (active W .c₂) .fst false := by
    have ht := congrArg Matrix.conjTranspose (hc.answer_eq false s)
    rwa [conjTranspose_mul,(hc.proj _).hermitian,(hc.event_proj _ _).hermitian,
      (hc.event_proj _ _).hermitian] at ht
  rw [selected,he,hc.event_eq .snd,Matrix.smul_mul,Matrix.add_mul,hc.event_left]
  cases s <;> simp [middle,Reader.flip]

theorem Related.opposite (h : Related a W)
    (he : Near a k (middle W * firstAxis W false) B) :
    Near a (25376+k) (middle W * firstAxis W true) Bᴴ := by
  have ht := he.adj
  have hp : IsProjection (firstAxis W false) := (h.resolution _).proj _
  rw [conjTranspose_mul,h.middle_star,hp.hermitian] at ht
  exact (h.through_axis true).trans ht

theorem Related.output_pair (h : Related a W)
    {P Q : Square d} (hp : Near a 102680 P (firstAxis W false))
    (hq : Near a 102680 Q (firstAxis W true))
    (he : Near a 461766 (middle W * firstAxis W false) B) (s : Bool) :
    Near a 1200000 (selected W s) (graph P Q B s) := by
  have hv := h.B_event.left h.middle_bound
  rw [Matrix.mul_add] at hv
  have ht := hv.trans (he.add (h.opposite he))
  have hu := h.B_event.trans (hp.rev.add hq.rev)
  rw [h.selected_eq,graph]
  exact ((hu.add (near_flip s ht)).scale half_norm).weak (by decide)

end BoundaryDomains.Compiler
