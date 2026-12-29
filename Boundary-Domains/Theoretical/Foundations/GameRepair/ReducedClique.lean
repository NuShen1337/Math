import Theoretical.Foundations.GameRepair.ResidualStep

/-! # Projecting the rest of the answer list after choosing one block -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

variable {s : Finset I} {i : I} {M N : Table I d}

theorem Controlled.reduce (h : Controlled (insert i s) M z) (hi : i ∉ s)
    (hz : 0 ≤ z) (hu : z < 1) :
    ∃ N : Table I d, Controlled s N (z/(1-z)) ∧
      ∀ j ∈ s, ImageOf (M i) (M j) (N j) z := by
  have hm (j) (hj : j ∈ s) := h.proj j (mem_insert_of_mem hj)
  have hp := h.proj i (mem_insert_self _ _)
  have hx (j) (hj : j ∈ s) : ‖M i * M j‖ ≤ z :=
    h.edge _ (mem_insert_self _ _) _ (mem_insert_of_mem hj) (fun e => hi (e ▸ hj))
  choose! N hn using fun j hj => image_exists hp (hm j hj) (hx j hj) hu
  refine ⟨N,⟨fun j hj => (hn j hj).proj,?_⟩,hn⟩
  intro j hj k hk hjk
  exact (hn j hj).next (hn k hk) hp (hm j hj) hz hu
    (h.edge _ (mem_insert_of_mem hj) _ (mem_insert_of_mem hk) hjk)

end BoundaryDomains.Saturation
