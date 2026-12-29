import Statement.Bounds.Anchors.MarkBlocks
import Theoretical.Bounds.Weights.GramLower
import Theoretical.Foundations.Costs.SupportBasis

/-! # Real frames for a prescribed profile, allowing empty column blocks -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {r : V → ℕ} {k l : ℕ}

variable {P : Projections V d}

theorem support_frame {Q : Block ℝ d d} (h : IsProjection Q) (hr : Q.rank = k) :
    ∃ U : Block ℝ d k, Uᴴ*U = 1 ∧ U*Uᴴ = Q := by
  subst k
  exact h.basis

theorem support_table (hp : ∀ v, IsProjection (P v)) (hr : ∀ v, (P v).rank = r v) :
    ∃ X : ∀ v, Block ℝ d (r v), (∀ v, (X v)ᴴ * X v = 1) ∧ ∀ v, X v * (X v)ᴴ = P v := by
  choose X hi he using fun v => support_frame (hp v) (hr v)
  exact ⟨X,hi,he⟩

theorem Represents.profile {A : Chart (Index r) B} {Y : Points (Index r) B m}
    (h : Represents A b Y P) (v : V) : IsProjection (P v) ∧ (P v).rank = r v := by
  obtain ⟨X,hx,he,_⟩ := h
  rw [← he]
  exact frame_projection (hx v)

end BoundaryDomains.Bounds.Anchor
