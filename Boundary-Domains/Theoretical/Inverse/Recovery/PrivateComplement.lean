import Theoretical.Inverse.CostGraph.Restriction
import Theoretical.Inverse.Cells.MarkCharges
import Theoretical.Inverse.LocalEstimates.ErrorSums
import Theoretical.Inverse.LocalEstimates.ErrorProducts

/-! # Bounding the overlap with the ten complementary axes -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable {X : Table J d}

theorem reduced_complement {T : Table Axis d} (hf : ∑ i, T i = 1) {H : Square d}
    (hc : ∀ i : Axis, i ≠ 0 → Near a 22 (T i * H) 0) :
    Near a 220 ((1-T 0)*H) 0 := by
  let S := Finset.univ.erase (0:Axis)
  have he := Near.sum (T := S) (G := fun i => T i * H) (H := fun _ => 0)
    (fun i hi => hc i (Finset.mem_erase.mp hi).1)
  have hu : ∑ i ∈ S, T i = 1 - T 0 := by
    rw [eq_sub_iff_add_eq,← hf]
    exact Finset.sum_erase_add _ _ (Finset.mem_univ _)
  rw [← Matrix.sum_mul,hu,Finset.sum_const_zero,show S.card = 10 by decide] at he
  exact he

theorem private_complement {Q : AllFrames L d}
    (h : Fits F (sharpEdge L) z (Sum.elim P X))
    (hq : Repairs (setup L).layout P z Q) (hc : ChargedRow L P z a j)
    (hv : ∀ i, Near a 21 (Q.base (some (Wsite L j)) i) (P (otherAxis L j i))) :
    Near a 241 ((1-P (Wnode L j)) * X j) 0 := by
  have hb := hc.private_base (active_w L j)
  have hx : IsProjection (X j) := h.proj (.inr j)
  have he (i : Axis) (hi : i ≠ 0) :
      Near a 22 (Q.base (some (Wsite L j)) i * X j) 0 :=
    ((hv i).right hx.norm_le_one).trans (Covers.edge hb (data_product h j i hi))
  have hm := reduced_complement (hq.base _).full he
  exact (((Near.refl a 0 (1 : Square d)).sub (hv 0).rev).right hx.norm_le_one).trans hm

end BoundaryDomains.Compiler
