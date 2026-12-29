import Theoretical.Inverse.ArenaTransfer.CornerPartial
import Theoretical.Foundations.GameLoss.PartialLoss

/-! # The half-rank charge in the original ambient space -/

noncomputable section
namespace BoundaryDomains.Controller

open Matrix Finset Saturation Payment Reader Effective
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {m n d k : ℕ} {G : Arena m n} {H : Games} {f : ℕ → ℕ}

variable {P : Square d} {g : Fin (m*n) → Square d}
variable {M : Strategy m n d} {U : Block ℂ d k}

theorem partial_corner_bound (hs : separate G) (hl : G.sound (1/2))
    (hp : IsStarProjection P) (hg : Partial (expandedGame G) P g) :
    (P.rank:ℝ)/2 ≤ (∑ x, ((P.rank:ℝ)-∑ a, ((rowEntries g x a).rank:ℝ))) +
      ∑ x, ∑ y, ∑ a, ∑ b, if G.rejects x y a b then
        (rowEntries g x a * rowEntries g y b).trace.re else 0 := by
  by_cases h : P = 0
  · subst P
    have hg0 : g = 0 := by
      ext i : 1
      exact (hg.inside i).symm.trans (Matrix.zero_mul _)
    subst g
    simp [rowEntries]
  have hd := positive_rank_of_ne_zero h
  obtain ⟨U,_,hU⟩ := (Free.matrix_proj.mp hp).basis
  have hv := Arena.partial_loss hl hs.zero hd (support_rows hg hU)
  simpa only [support_ranks hg hU,support_traces hg hU] using hv

end BoundaryDomains.Controller
