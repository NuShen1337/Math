import Paper.Bounds.EdgeCorrection.HighCut

/-! # Trace control of the correction beyond a positive threshold -/

noncomputable section
namespace BoundaryDomains.Bounds.Spectral

open Matrix Finset Reduction Factor Unitary
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {n d k m : ℕ} {X Y Z A H P Q : Square n} {w t : ℝ}
variable {V : Type} [Fintype V] {E : V → V → Prop} {r : V → ℕ}
  {e : (Σ v, Fin (r v)) ≃ Fin n} {Δ : ℕ}

theorem high_trace (e : (Σ v, Fin (r v)) ≃ Fin n) (hs : ∀ u v, E u v → E v u)
    (hL : ∀ u, ¬ E u u) (hh : H.PosSemidef) (hw : 0 ≤ w)
    (he : ∀ u v, E u v → ‖block ℂ e u v H‖ ≤ w) (hr : H.rank ≤ d) (ht : 0 < t) :
    (above (corrected_positive e hs hh) t:ℝ) ≤ (d:ℝ) + 2*(d:ℝ)*edgeNumber E*w/t := by
  let C := blockAddition E e H
  let L := normalizer (rootSum E e H)
  have hc : C.PosSemidef := (block_positive e hs hh.isHermitian).posSemidef
  obtain ⟨B,_,hb,hb'⟩ := truncate hc ht.le
  have hm : ‖edgeNormalized E e H - L*(H+B)*L‖ ≤ t := by
    change ‖L*(H+C)*L-L*(H+B)*L‖ ≤ t
    rw [← Matrix.sub_mul,← Matrix.mul_sub,add_sub_add_left_eq_sub]
    exact (cut_contraction (roots_positive E e H) _).trans hb
  have ha := (high_rank (corrected_positive e hs hh) hm).trans
    ((rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (rank_sum_le H B)))
  have hn : (B.rank:ℝ) ≤ 2*(d:ℝ)*edgeNumber E*w/t := by
    rw [hb',le_div_iff₀ ht]
    exact (trace_above hc t).trans (addition_trace_bound e hL hw he hr)
  apply (Nat.cast_le (α:=ℝ)).mpr ha |>.trans
  rw [Nat.cast_add]
  exact add_le_add (Nat.cast_le.mpr hr) hn

theorem almost_gram (e : (Σ v, Fin (r v)) ≃ Fin n) (hn : 0 < n)
    (hs : ∀ u v, E u v → E v u) (hL : ∀ u, ¬ E u u) (hh : H.PosSemidef) (hw : 0 ≤ w)
    (he : ∀ u v, E u v → ‖block ℂ e u v H‖ ≤ w) (hr : H.rank ≤ d) (ht : 0 < t) :
    1 - (d:ℝ)/n - 2*(d:ℝ)*edgeNumber E*w/((n:ℝ)*t) ≤
      1 - (above (corrected_positive e hs hh) t:ℝ)/n := by
  rw [sub_sub,mul_comm (n:ℝ) t,← div_div,← add_div]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (high_trace e hs hL hh hw he hr ht)
    (Nat.cast_pos.mpr hn).le) _

end BoundaryDomains.Bounds.Spectral
