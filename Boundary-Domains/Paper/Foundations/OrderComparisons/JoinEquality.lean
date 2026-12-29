import Paper.Foundations.Packing.JoinBounds
import Theoretical.Foundations.RankObstruction.Integral

/-! # Equality excludes every positive rank in the smaller summand -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d : ℕ} {V : Type*} {P Q : Square d}

theorem join_equality {W : Type*} [Fintype V] [Fintype W] {F : Coeff}
    {G : SimpleGraph V} {H : SimpleGraph W} {z a : ℝ} {A : Table (V ⊕ W) d}
    (hd : 0 < d) (hp : Fits F (graphJoin G H).Adj z A)
    (hz : 0 ≤ z) (hu : z < 1) (ha : envelope .complex G.Adj (z/(1-z)) ≤ a)
    (hW : (Fintype.card W:ℝ) < a) (hs : a ≤ score A) :
    ∀ w, A (.inr w) = 0 := by
  obtain ⟨r,hr,hb⟩ := join_tradeoff hp hz hu ha
  have he : a*d ≤ totalRank A := (le_div_iff₀ (by positivity : 0 < (d:ℝ))).mp hs
  intro w
  by_contra h
  have hp : 0 < (r:ℝ) := by exact_mod_cast (positive_rank_of_ne_zero h).trans_le (hr w)
  linarith [mul_pos (sub_pos.mpr hW) hp]

end BoundaryDomains.OrderAudit
