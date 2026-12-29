import Theoretical.Inverse.OrderWindow.ProfileOrder

/-! # Logarithmic height and dyadic depth along powers of two -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock
open scoped Classical

variable {V J W U : Type} [Fintype V] [Fintype W] [Fintype U] [Fintype J]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k Q : ℕ}

theorem log_two_pos : 0 < log 2 :=
  Real.log_pos (by norm_num)

theorem weight_at_power (L : Curve) (n : ℕ) :
    L.window (2^n) = L.heightCost (2^n) := by
  apply max_eq_left
  rw [Nat.factorization_pow_self Nat.prime_two,Curve.depthCost,Curve.heightCost,
    Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have h₁ : 1+(n:ℝ)*log 2 ≤ 1+n := by
    apply add_le_add le_rfl
    exact mul_le_of_le_one_right (by positivity) (by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have hm := L.m_positive
  apply le_trans (Real.rpow_le_rpow_of_exponent_le (by simp : (1:ℝ) ≤ 1+n)
    (show -(L.m+1) ≤ -L.m by linarith))
  have := log_two_pos
  exact Real.rpow_le_rpow_of_nonpos (by positivity) h₁ (neg_nonpos.mpr hm.le)

theorem height_limit (L : Curve) : Tendsto L.heightCost atTop (𝓝 0) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  exact (tendsto_rpow_neg_atTop L.m_positive).comp (tendsto_atTop_add_const_left _ 1 ht)

theorem window_limit (L : Curve) :
    Tendsto (fun n : ℕ => L.window (2^n)) atTop (𝓝 0) := by
  simp only [weight_at_power]
  exact (height_limit L).comp dyadic

theorem positive_interval {P : ℝ → Prop} (h : ∀ᶠ z : ℝ in 𝓝[>] 0, P z) :
    ∃ s : ℝ, 0 < s ∧ ∀ z : ℝ, 0 < z → z ≤ s → P z := by
  obtain ⟨s,hs,hp⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  exact ⟨s,hs,fun _ hz ht => hp ⟨hz,ht⟩⟩

theorem widen {τ : ℝ} (h : Reaches F G.Adj z τ d) (he : z ≤ t) :
    Reaches F G.Adj t τ d := by
  obtain ⟨hd,P,hp,hs⟩ := h
  exact ⟨hd,P,hp.widen he,hs⟩

end BoundaryDomains.Joint
