import Theoretical.Foundations.Retained.TrimLoss
import Theoretical.Foundations.Retained.TrimCap
import Statement.Foundations.Padded.PaddedModel
import Statement.Foundations.Oracle.JumpData

/-! # Volume I, Sections 29 and 30. The true vertex count in the window -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset Reader Bounds
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m n b : ℕ} {z t ε : ℝ} {F : Coeff}
variable {G : Arena m n} {L : Table (Node m n) d} {M N K : Strategy m n d}
variable {x y : Fin m} {a c : Fin n}

theorem Arena.vertex_comparison (G : Arena m n) (hz : 0 ≤ z)
    (hs : (G.vertices.card:ℝ)*z < 1) (hn : ∀ x, (G.allowed x).Nonempty) :
    envelope F G.trimmed.Adj z ≤
      (m:ℝ)-1+G.syncValue + 16*((G.vertices.card:ℝ)*z)^2 := by
  simpa only [sub_sub_eq_add_sub,add_sub_right_comm] using
    (Arena.vertex_window (F := F) G.sync_sound hz hs hn)

theorem Arena.trimmed_small (ht : G.sound (1/2)) (hz : 0 ≤ z)
    (hs : 16*(G.vertices.card:ℝ)*z ≤ 1) (hn : ∀ x, (G.allowed x).Nonempty) :
    envelope F G.trimmed.Adj z ≤ (m:ℝ)-1/2+1/16 := by
  have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) G.vertices.card) hz
  have hu : 16*((G.vertices.card:ℝ)*z) ≤ 1 := by rwa [← mul_assoc]
  refine (Arena.vertex_window ht hz (by linarith) hn).trans (add_le_add (le_refl _) ?_)
  nlinarith [mul_le_mul_of_nonneg_right hu hp]

theorem Arena.trimmed_constant (G : Arena m n) (e : ℕ)
    (hc : ∀ x, (G.allowed x).Nonempty)
    (hy : Effective.Halt e → G.perfect) (hn : ¬Effective.Halt e → G.sound (1/2)) :
    Constant G.trimmed m (Effective.Halt e) := by
  have hr := G.row_size ⟨0,G.questions⟩
  have hb := lt_of_lt_of_le (card_pos.mpr (hc _)) hr
  rw [← Fintype.card_coe] at hb
  refine ⟨G.questions,hb,?_,?_,?_⟩
  · intro z hz hs
    rw [Fintype.card_coe] at hs
    exact envelope_le hz fun d hd U h => Arena.window_cap h hd hz (by linarith) hc
  · intro hh
    obtain ⟨d,hd,U,hU,he⟩ := Arena.trimmed_perfect (hy hh)
    obtain ⟨V,hV,hv⟩ := optimum_attained .complex G.trimmed.Adj d (le_refl 0)
    have hu : optimum .complex G.trimmed.Adj d 0 ≤ strict .complex G.trimmed.Adj :=
      hv.ge.trans (hV.le_envelope hd)
    exact ⟨d,hd,le_antisymm (hu.trans ((strict_le_soft _ _).trans G.trimmed_cap))
      (he.ge.trans hU.le_optimum)⟩
  · intro hh z hz hs
    rw [Fintype.card_coe] at hs
    exact Arena.trimmed_small (hn hh) hz hs hc

end BoundaryDomains.Saturation
