import Theoretical.Foundations.PrintedCorrection.PanelRecovery
import Theoretical.Inverse.LocalEstimates.Comparisons
import Theoretical.Foundations.Reader.ReaderBlock

/-! # Combining spare axes while charging only lost dimensions -/

noncomputable section
namespace BoundaryDomains.PrintedCorrection

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator

variable {k d n s : ℕ} {F : Coeff} {z : ℝ}

open Gauge

variable {X Y : Table (Positions k) d} {c : ℕ}

theorem close_active (hz : 0 ≤ z) (c : ℕ) (u v : Square d)
    (h : ‖u-v‖ ≤ 2*((k:ℝ)+4)*z) : Near (scale k hz c) 21 u v := by
  refine ⟨0,?_,?_⟩
  · rw [sub_zero,Nat.cast_ofNat]
    exact h.trans (scale_large k hz c).2.1
  · rw [rank_zero,Nat.cast_zero]
    exact mul_nonneg (by positivity) (scale k hz c).valid

theorem close_spares (hz : 0 ≤ z) (hy : Clique Y) (hc : d-totalRank X ≤ c)
    (hr : ∀ i, (Y i).rank = (X i).rank)
    (hn : ∀ i, ‖Y i - X i‖ ≤ 2*((k:ℝ)+4)*z) (i : Fin 7) :
    Near (scale k hz c) 21 (Correction.completed (Y ∘ Sum.inl) (.inr i))
      (if i = 0 then ∑ j : Fin k, X (.inr j) else 0) := by
  rw [Correction.completed]
  split
  · refine ⟨1 - ∑ i, Y i,?_,?_⟩
    · have he : 1 - ∑ a : Answer, (Y ∘ Sum.inl) a - (∑ j : Fin k, X (.inr j)) -
          (1 - ∑ i, Y i) = ∑ j : Fin k, (Y (.inr j) - X (.inr j)) := by
        rw [Fintype.sum_sum_type (f := Y),Finset.sum_sub_distrib]
        simp only [Function.comp_apply]
        abel
      rw [he,Nat.cast_ofNat]
      refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => hn (.inr j)).trans ?_)
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact (scale_large k hz c).2.2
    · rw [rank_remainder hy hr]
      simp only [scale,Nat.cast_ofNat]
      linarith [(Nat.cast_le.mpr hc : (d-totalRank X:ℕ) ≤ (c:ℝ)),Nat.cast_nonneg (α := ℝ) c]
  · apply close_active
    rw [sub_zero,norm_zero]
    positivity

theorem resolved_panel (hz : 0 ≤ z) (hw : ((k:ℝ)+4)*z < 1)
    (h : Fits F (fun i j => i ≠ j) z X) (hc : d-totalRank X ≤ c) :
    ∃ W : Table Slot d, Clique W ∧ totalRank W = d ∧
      (∀ a, (W (.inl a)).rank = (X (.inl a)).rank) ∧
      (∀ a, Near (scale k hz c) 21 (W (.inl a)) (X (.inl a))) ∧
      ∀ i : Fin 7, Near (scale k hz c) 21 (W (.inr i))
        (if i = 0 then ∑ j : Fin k, X (.inr j) else 0) := by
  obtain ⟨Y,hy,hr,hn⟩ := panel_recovery h hz hw
  have hq : Clique (Y ∘ Sum.inl) :=
    ⟨fun _ => hy.proj _,fun _ _ hne => hy.orth _ _ (Sum.inl_injective.ne hne)⟩
  exact ⟨_,Correction.completed_clique hq,Correction.completed_full hq,
    fun a => hr (.inl a),fun a => close_active hz c _ _ (hn (.inl a)),close_spares hz hy hc hr hn⟩

end BoundaryDomains.PrintedCorrection
