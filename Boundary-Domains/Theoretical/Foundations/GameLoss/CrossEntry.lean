import Theoretical.Foundations.GameLoss.EnergyRecord

/-! # One rejected pair in two distinct answer lists -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

open Bounds

variable {N K : Strategy m n d}

theorem cross_entry (h : Fits F G.graph.Adj z L) (hr : Patched L N z)
    (hxy : x ≠ y) (ht : 0 < G.weight x y) (a b : Fin n) :
    G.cost N x y a b ≤ 3*(energy (N x a-answers L x a) +
      energy (N y b-answers L y b) + (d:ℝ)*z^2) := by
  have hp : IsProjection (answers L x a) := h.proj _
  have hq : IsProjection (answers L y b) := h.proj _
  have h₁ := (hr.row x).proj a
  have h₂ := (hr.row y).proj b
  rw [Arena.cost]
  split
  · rename_i hb
    have he : ‖answers L x a * answers L y b‖ ≤ z :=
      h.edge _ _ (Arena.cross_edge hxy ⟨ht,hb⟩)
    rw [← pair_as_trace h₁]
    exact (port_overlap h₁ h₂ hp hq).trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (raw_edge hp hq he)) (by norm_num))
  · exact mul_nonneg (by norm_num) (add_nonneg
      (add_nonneg (energy_nonneg _) (energy_nonneg _)) (by positivity))

end BoundaryDomains.Saturation
