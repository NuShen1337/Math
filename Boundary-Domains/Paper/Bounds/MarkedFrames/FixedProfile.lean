import Paper.Bounds.MarkedFrames.ReadFrame
import Paper.Bounds.MarkedFrames.PlotFrame
import Paper.Bounds.MarkedFrames.NormalizedTrace

/-! # Reading a fixed rank profile from a marked distance table in both directions -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {r : V → ℕ} {k l : ℕ}

variable [Fintype V]

theorem fixed_profile (A : Chart (Index r) B) (hb : 0 < b) (hr : 0 < ∑ v, r v) :
    (∀ m (Y : Points (Index r) B m), Marked A b Y →
      B < m ∧ ∃ P : Projections V (m-B), Represents A b Y P ∧
        (∀ v, IsProjection (P v) ∧ (P v).rank = r v) ∧
        (∑ v, ((P v).rank:ℝ))/((m-B:ℕ):ℝ) = (∑ v, (r v:ℝ))/((m-B:ℕ):ℝ) ∧
        (∀ v w, ‖P v*P w‖ = ‖mark A b Y v w‖/(2*b^2)) ∧
        ∀ edges : Finset (V × V),
          (∑ e ∈ edges, (P e.1 * P e.2).trace)/((m-B:ℕ):ℝ) =
            (∑ e ∈ edges, energy (mark A b Y e.1 e.2))/(4*b^4*((m-B:ℕ):ℝ))) ∧
    (∀ d (P : Projections V d), (∀ v, IsProjection (P v)) → (∀ v, (P v).rank = r v) →
      ∃ Y : Points (Index r) B (B+d), Marked A b Y ∧ Represents A b Y P) := by
  refine ⟨?_,fun _ _ hp h => plot_frame A b hp h⟩
  intro m Y hY
  obtain ⟨_,P,h⟩ := read_frame hb hY
  exact ⟨Nat.sub_pos_iff_lt.mp (h.positive_dimension hr),P,h,h.profile,h.sum_rank,
    h.cross_norm hb,h.sum_trace hb⟩

end BoundaryDomains.Bounds.Anchor
