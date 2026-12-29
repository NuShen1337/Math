import Statement.Inverse.Repair.QuestionData
import Theoretical.Inverse.LocalEstimates.ErrorSums
import Theoretical.Inverse.LocalEstimates.ErrorProducts
import Theoretical.Foundations.Reader.SignRules

/-! # The common corner estimate and the four conflict products -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

variable {K R : Type} {D : Layout R K} {P : Table (Site R K) d} {a : Gauge.Allowance}
open Gauge

variable {W : Panels d} {H : Square d} {T : Question d}

theorem Related.corners (h : Related a W) (s t : Prompt) :
    Near a 294 (sector W s) (sector W t) := by
  have hh := Near.sum (T := Finset.univ) (G := fun i => W s (.inr i))
    (H := fun i => W t (.inr i)) (fun i _ => h.spares s t i)
  rw [Finset.card_univ,Fintype.card_fin] at hh
  exact (Near.refl a 0 (1 : Square d)).sub hh

theorem Related.events (h : Related a W) {c : Contact} (hc : c ∈ contacts) (s : Bool) :
    Near a 172 (event (active W c.row) c.left s *
      event (active W c.column) c.right (!s)) 0 := by
  have hh t u := h.forbidden c hc s t u
  have ht := ((hh false false).add (hh false true)).add
    ((hh true false).add (hh true true))
  simp only [add_zero] at ht
  rw [event,event,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
  exact ht

theorem sign_norm (h : Resolution H T) (c : Cell) : ‖sign T c‖ ≤ 1 := by
  have hh := h.proj_total.norm_le_one
  have he : (sign T c)ᴴ * sign T c = H := by rw [h.sign_star,h.sign_square]
  rw [← he,l2_opNorm_conjTranspose_mul_self] at hh
  nlinarith [norm_nonneg (sign T c)]

theorem Related.bound (h : Related a W) (p : Prompt) (c : Cell) :
    ‖sign (active W p) c‖ ≤ 1 := by
  exact sign_norm (h.resolution _) _

end BoundaryDomains.Compiler
