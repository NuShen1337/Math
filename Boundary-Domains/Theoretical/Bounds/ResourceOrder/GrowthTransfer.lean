import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.EReal.Inv
import Statement.Bounds.Spectra.CostData

/-! # How a power change of scale changes logarithmic order bounds -/

noncomputable section
namespace BoundaryDomains.Bounds.Experiment

open Real Filter Topology

variable {X Y : Type*} (A : Experiment X) (B : Experiment Y)
  {a b α t K L c : ℝ} {n : ℕ}

theorem rescaled_limits (hK : 0 < K) (hL : 0 < L) (hn : 0 < n) :
    Tendsto (fun z : ℝ => K*z) (𝓝[>] 0) (𝓝[>] 0) ∧
    Tendsto (fun z : ℝ => (z/L)^n) (𝓝[>] 0) (𝓝[>] 0) := by
  have hz := nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Set.Ioi 0)
  have h : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right hz
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨by simpa using h.const_mul K,?_⟩,
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [zero_pow hn.ne'] using (h.div_const L).pow n,?_⟩⟩
  · exact eventually_mem_nhdsWithin.mono fun z (hz : 0 < z) => mul_pos hK hz
  · exact eventually_mem_nhdsWithin.mono fun z (hz : 0 < z) => pow_pos (div_pos hz hL) n

theorem log_exponents (ha : 0 < a) (hb : 0 < b) (hp : 0 < α)
    (hK : 0 < K) (hL : 0 < L) (hn : 0 < n)
    (hy : ∀ᶠ w : ℝ in 𝓝[>] 0, ∃ D : ℝ, 0 < D ∧ B.actual w (t+c) = D ∧
      a*w^(-α) ≤ log D ∧ log D ≤ b*w^(-α))
    (comp : ∀ z : ℝ, 0 < z → B.actual (K*z) (t+c) / ((11:ℝ):EReal) ≤ A.actual z t ∧
      A.actual z t ≤ B.actual ((z/L)^n) (t+c)) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ᶠ z : ℝ in 𝓝[>] 0,
      ∃ D : ℝ, 0 < D ∧ A.actual z t = D ∧ l*z^(-α) ≤ log D ∧
        log D ≤ u*z^(-((n:ℝ)*α)) := by
  obtain ⟨h₁,h₂⟩ := rescaled_limits hK hL hn
  refine ⟨a*K^(-α)/2,b/L^(-((n:ℝ)*α)),by positivity,by positivity,?_⟩
  have hr := (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hp)).eventually
    (eventually_ge_atTop (log 11/(a*K^(-α)/2)))
  filter_upwards [eventually_mem_nhdsWithin,h₁.eventually hy,h₂.eventually hy,hr]
    with z hz hl hu ht
  change 0 < z at hz
  obtain ⟨l,hl,hx,hm,_⟩ := hl
  obtain ⟨u,hu,hy,_,hk⟩ := hu
  obtain ⟨hd,he⟩ := comp z hz
  rw [hx,← EReal.coe_div] at hd
  rw [hy] at he
  have hA := EReal.coe_toReal (he.trans_lt (EReal.coe_lt_top _)).ne
    ((EReal.bot_lt_coe _).trans_le hd).ne'
  rw [← hA,EReal.coe_le_coe_iff] at hd he
  have hl' : 0 < l/11 := by positivity
  refine ⟨_,hl'.trans_le hd,hA.symm,?_,?_⟩
  · apply le_trans _ (Real.log_le_log hl' hd)
    rw [Real.log_div hl.ne' (by norm_num)]
    rw [Real.mul_rpow hK.le hz.le] at hm
    have hlog := (div_le_iff₀' (show 0 < a*K^(-α)/2 by positivity)).mp ht
    linarith
  · apply (Real.log_le_log (hl'.trans_le hd) he).trans
    rw [← Real.rpow_natCast,← Real.rpow_mul (div_nonneg hz.le hL.le),mul_neg,
      Real.div_rpow hz.le hL.le] at hk
    exact hk.trans_eq (by ring)

end BoundaryDomains.Bounds.Experiment
