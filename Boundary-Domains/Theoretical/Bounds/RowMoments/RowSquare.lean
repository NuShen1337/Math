import Theoretical.Bounds.RowMoments.IncrementSquare
import Theoretical.Bounds.Binary.RevealSum

/-! # An exact energy decomposition -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}
variable {r : A → Fin m} {c : A → ℝ} {f g : Word A → ℝ}

theorem energy_decomposition (hn : normalized r c) (w : Weight A) (x : Word A) :
    (∑ i, (running r c w univ x i)^2) - m =
      fluctuation r c w x - penalty c w x := by
  have ht := telescope (fun S => ∑ i, (running r c w S x i)^2)
  have h0 : (∑ i, (running r c w ∅ x i)^2) = 0 := by simp [running]
  simp only [row_increment,h0,sub_zero,sum_add_distrib,sum_sub_distrib,row_mass hn] at ht
  unfold fluctuation penalty
  linarith only [ht]

end BoundaryDomains.Bounds.Local
