import Theoretical.Inverse.ArenaTransfer.GroupLabels

/-! # A sum over a question visits exactly one row -/

noncomputable section
namespace BoundaryDomains.Controller

open Matrix Finset Saturation Payment Reader Effective
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {m n d k : ℕ} {G : Arena m n} {H : Games} {f : ℕ → ℕ}

theorem question_sum {R : Type} [AddCommMonoid R] (G : Arena m n) (g : Fin (m*n) → R)
    (x : Fin m) : ∑ i ∈ (expandedGame G).answers x, g i = ∑ a, g (entry x a) := by
  rw [Game.answers,sum_filter,← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  change (∑ y, ∑ a, if source (entry y a) = x then g (entry y a) else 0) = _
  simp [source_entry]

theorem query_sums (G : Arena m n) (g : Fin (m*n) → Square d) (k : ℕ) :
    (∑ x, ((k:ℝ)-∑ i ∈ (expandedGame G).answers x, ((g i).rank:ℝ))) =
      ∑ x, ((k:ℝ)-∑ a, ((rowEntries g x a).rank:ℝ)) := by
  exact sum_congr rfl fun x _ =>
    congrArg ((k:ℝ)-·) (question_sum G (fun i => ((g i).rank:ℝ)) x)

end BoundaryDomains.Controller
