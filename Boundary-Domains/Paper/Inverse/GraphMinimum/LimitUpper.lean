import Paper.Inverse.GraphMinimum.MeetScore

/-! # Letting the threshold decrease after taking the infimum over orders -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem vanishing_errors [Fintype V] [Fintype J] (G : V → V → Prop)
    (L : J → Expr I) (a b c : ℝ) (hb : 0 ≤ b)
    (h : ∀ d, 0 < d → ∀ z : ℝ, 0 ≤ z → z ≤ 1/2 →
      a - price .complex L d z ≤ optimum .complex G d (b*z) + c*z) :
    a - limiting .complex L ≤ soft .complex G := by
  apply le_soft
  intro t ht
  obtain ⟨u,_,hu,he⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hh := tendsto_const_nhds (x:=envelope .complex G t) (f:=(atTop:Filter ℕ)) |>.add (he.const_mul c)
  rw [mul_zero,add_zero] at hh
  apply ge_of_tendsto hh
  have h₀ := he.const_mul b
  rw [mul_zero] at h₀
  filter_upwards [he.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),
    h₀.eventually_lt_const ht] with n hn hn'
  change a - limiting .complex L ≤ envelope .complex G t + c*u n
  rw [sub_le_comm]
  apply le_trans _ (best_le_limiting .complex L (hu n))
  apply le_best
  intro d hd
  rw [sub_le_comm]
  have hp := mul_nonneg hb (hu n).le
  exact (h d hd _ (hu n).le hn.le).trans (add_le_add
    ((optimum_le_envelope _ _ hd hp).trans (envelope_mono _ _ hp hn'.le)) le_rfl)

end BoundaryDomains.Minimum
