import Theoretical.Foundations.GameLoss.CostComparison
import Theoretical.Foundations.GameLoss.VacancyBounds

/-! # The supported rejection terms dominate each tested question pair -/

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

theorem supported_nonnegative (hr : ∀ x, Clique (N x)) (G : Arena m n)
    (x y : Fin m) (a b : Fin n) :
    0 ≤ if G.rejects x y a b then (N x a*N y b).trace.re else 0 := by
  split
  · rw [← pair_as_trace ((hr x).proj a)]
    exact overlap_nonneg ((hr x).proj a) ((hr y).proj b)
  · exact le_rfl

theorem tested_le_total (hr : ∀ x, Clique (N x)) (hxy : 0 < G.weight x y) :
    (∑ a, ∑ b, G.cost N x y a b) ≤
      ∑ i, ∑ j, ∑ a, ∑ b, if G.rejects i j a b then (N i a*N j b).trace.re else 0 := by
  let f (i j : Fin m) := ∑ a, ∑ b, if G.rejects i j a b then (N i a*N j b).trace.re else 0
  have hf (i j) : 0 ≤ f i j :=
    sum_nonneg fun a _ => sum_nonneg fun b _ => supported_nonnegative hr G i j a b
  have h₁ := single_le_sum (f := f x) (fun j _ => hf x j) (mem_univ y)
  have h₂ := single_le_sum (f := fun i => ∑ j, f i j)
    (fun i _ => sum_nonneg fun j _ => hf i j) (mem_univ x)
  refine le_trans ?_ (h₁.trans h₂)
  simp only [f,Arena.rejects,Arena.cost,hxy,true_and,le_refl]

end BoundaryDomains.Saturation
