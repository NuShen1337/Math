import Theoretical.Bounds.MarkedFrames.MarkedValues
import Theoretical.Bounds.MarkedFrames.RealSupport

/-! # Normalized rank and trace in the space remaining after the anchors -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

variable {r : V → ℕ} {k l : ℕ}

variable {A : Chart (Index r) B} {Y : Points (Index r) B m}
    {P : Projections V d}

theorem Represents.sum_trace (h : Represents A b Y P) (hb : 0 < b)
    (edges : Finset (V × V)) :
    (∑ e ∈ edges, (P e.1 * P e.2).trace)/(d:ℝ) =
      (∑ e ∈ edges, energy (mark A b Y e.1 e.2))/(4*b^4*d) := by
  simp only [h.cross_energy,← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (by positivity : (4:ℝ)*b^4 ≠ 0)]

variable [Fintype V]

theorem Represents.sum_rank (h : Represents A b Y P) :
    (∑ v, ((P v).rank:ℝ))/(d:ℝ) = (∑ v, (r v:ℝ))/(d:ℝ) := by
  simp only [fun v => (h.profile v).2]

theorem Represents.positive_dimension (h : Represents A b Y P) (hr : 0 < ∑ v, r v) :
    0 < d := by
  obtain ⟨v,_,hv⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hr
  rw [← (h.profile v).2] at hv
  exact hv.trans_le ((rank_le_card_height _).trans_eq (Fintype.card_fin _))

end BoundaryDomains.Bounds.Anchor
