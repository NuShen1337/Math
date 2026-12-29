import Theoretical.Inverse.ArenaTransfer.GroupLabels

/-! # Every rejected ordered pair is charged once -/

noncomputable section
namespace BoundaryDomains.Controller

open Matrix Finset Saturation Payment Reader Effective
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {m n d k : ℕ} {G : Arena m n} {H : Games} {f : ℕ → ℕ}

theorem cross_sum {R : Type} [AddCommMonoid R] (hs : separate G)
    (w : Fin (m*n) → Fin (m*n) → R) :
    (∑ p ∈ (expandedGame G).cross, w p.1 p.2) =
      ∑ x, ∑ y, ∑ a, ∑ b, if G.rejects x y a b then w (entry x a) (entry y b) else 0 := by
  let e : ((Fin m × Fin n) × (Fin m × Fin n)) ≃ (Fin (m*n) × Fin (m*n)) :=
    Equiv.prodCongr finProdFinEquiv finProdFinEquiv
  have he : (expandedGame G).cross = univ.filter (fun t => t ∈ (expandedGame G).cross) := by
    ext p
    simp
  rw [he,sum_filter,← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type,e,Equiv.prodCongr_apply]
  change (∑ x, ∑ a, ∑ y, ∑ b, if (entry x a,entry y b) ∈ (expandedGame G).cross
    then w (entry x a) (entry y b) else 0) = _
  simp only [cross_rejection hs]
  exact sum_congr rfl fun _ _ => sum_comm

end BoundaryDomains.Controller
