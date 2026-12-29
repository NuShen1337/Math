import Theoretical.Inverse.JointSlack.ScoreGrid
import Theoretical.Inverse.JointSlack.IrrationalResidue
import Paper.Inverse.Assembly.Assembly

/-! # The grid lower bound for a rational threshold -/

noncomputable section
namespace BoundaryDomains.Joint

open Filter Topology Real Asymptotics
open scoped Classical ENat

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
  {E : V → V → Prop} {F : Coeff} {z a b u v ε c C α β : ℝ} {d D m k p q Q : ℕ}

theorem rational_lower {j : ℤ} (hq : 0 < q)
    (h : Minimum F E z ((j:ℝ)/q) d) (he : 0 < ε)
    (hm : Reaches F E z ((j:ℝ)/q-ε) m) :
    min (1/((q:ℝ)*ε)) (d:ℝ) ≤ (m:ℝ) := by
  by_cases hl : (m:ℝ)*((q:ℝ)*ε) < 1
  · have ht := h.lower m ((denominator_reaches hq he.le hl).mp hm)
    exact (min_le_right _ _).trans (by exact_mod_cast ht)
  · exact (min_le_left _ _).trans ((div_le_iff₀ (by positivity)).mpr (le_of_not_gt hl))

theorem rational_tolerance {j : ℤ} (hq : 0 < q)
    (h : Minimum F E z ((j:ℝ)/q) d) (he : 0 < ε) :
    ∃ D, Minimum F E z ((j:ℝ)/q-ε) D ∧ min (1/((q:ℝ)*ε)) (d:ℝ) ≤ (D:ℝ) ∧
      D ≤ d ∧ ((d:ℝ)*((q:ℝ)*ε) ≤ 1 → D = d) := by
  obtain ⟨D,hd,hD⟩ := (h.hit.relax le_rfl (sub_le_self _ he.le)).exists_minimum
  refine ⟨D,hD,rational_lower hq h he hD.hit,hd,fun ht => le_antisymm hd ?_⟩
  by_contra! hl
  have hb : (D:ℝ)*((q:ℝ)*ε) < 1 :=
    (mul_lt_mul_of_pos_right (by exact_mod_cast hl : (D:ℝ) < d) (by positivity)).trans_le ht
  exact hl.not_ge (h.lower D ((denominator_reaches hq he.le hb).mp hD.hit))

end BoundaryDomains.Joint
