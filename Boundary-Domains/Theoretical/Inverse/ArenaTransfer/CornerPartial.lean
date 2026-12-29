import Theoretical.Inverse.ArenaTransfer.CornerBasis

/-! # Corner compression preserves row orthogonality, ranks and pair traces -/

noncomputable section
namespace BoundaryDomains.Controller

open Matrix Finset Saturation Payment Reader Effective
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {m n d k : ℕ} {G : Arena m n} {H : Games} {f : ℕ → ℕ}

variable {P : Square d} {g : Fin (m*n) → Square d}
variable {M : Strategy m n d} {U : Block ℂ d k}

theorem support_rows (hg : Partial (expandedGame G) P g) (hU : U*Uᴴ = P) (x : Fin m) :
    Clique (onSupport U (rowEntries g) x) := by
  have h := partial_entry_row hg x
  refine ⟨fun a => (corner_projection hU (h.proj a) (hg.inside _)).1,?_⟩
  intro a b hab
  unfold onSupport
  rw [corner_identity hU (show P * rowEntries g x b = rowEntries g x b from hg.inside _),
    h.orth a b hab,Matrix.mul_zero,Matrix.zero_mul]

theorem support_ranks (hg : Partial (expandedGame G) P g) (hU : U*Uᴴ = P)
    (x : Fin m) (a : Fin n) :
    (onSupport U (rowEntries g) x a).rank = (rowEntries g x a).rank :=
  (corner_projection hU ((partial_entry_row hg x).proj a) (hg.inside _)).2

theorem support_traces (hg : Partial (expandedGame G) P g) (hU : U*Uᴴ = P)
    (x y : Fin m) (a b : Fin n) :
    (onSupport U (rowEntries g) x a * onSupport U (rowEntries g) y b).trace =
      (rowEntries g x a * rowEntries g y b).trace :=
  corner_joint_trace hU (hg.inside _) (hg.inside _)

end BoundaryDomains.Controller
