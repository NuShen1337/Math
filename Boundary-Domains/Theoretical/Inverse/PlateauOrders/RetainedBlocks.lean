import Theoretical.Inverse.PhaseRates.PrimeScale
import Theoretical.Inverse.PhaseBudget.RateScaling

/-! # A fixed positive-cost block among repeated plateau blocks -/

noncomputable section
namespace BoundaryDomains.Plateau

open Filter Topology Real

variable {d n l : ℕ} {x : ℝ}

theorem block_count {e A s B : ℝ} (he : 0 < e) (hA : 0 < A)
    (hs : 0 < s) (hB : B < s / e) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, ∃ l : ℕ,
      1/(1+(l:ℝ))*e + A*x^2 ≤ x ∧ B*x ≤ 1/(1+(l:ℝ))*s ∧
      log (1+(l:ℝ)) ≤ 2 * Phase.rate x := by
  let a := ⌈2*A*e⌉₊
  let c := 2 + (a:ℝ)
  have hc : 0 < c := by unfold c; positivity
  have hx0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh : Tendsto (fun x : ℝ => e + c*x) (𝓝[>] 0) (𝓝 e) := by
    simpa using (hx0.const_mul c).const_add e
  have hs' : max 0 B * e < s := (lt_div_iff₀ he).mp (max_lt (div_pos hs he) hB)
  have hu : Tendsto (fun x : ℝ => A*x) (𝓝[>] 0) (𝓝 0) := by
    simpa using hx0.const_mul A
  have ht : Tendsto (fun x : ℝ => (e+c*x)*x) (𝓝[>] 0) (𝓝 0) := by
    simpa using hh.mul hx0
  filter_upwards [self_mem_nhdsWithin,hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    (hh.const_mul (max 0 B)).eventually (gt_mem_nhds hs'),
    ht.eventually (gt_mem_nhds zero_lt_one),Phase.time_tends.eventually (eventually_gt_atTop 1)]
    with x hx hu' hs'' ht' hw
  change 0 < x at hx
  change A*x < 1/2 at hu'
  change max 0 B * (e+c*x) < s at hs''
  change (e+c*x)*x < 1 at ht'
  let l : ℕ := a + ⌈e/x⌉₊
  let D := 1+(l:ℝ)
  have hd : 0 < D := by unfold D; positivity
  have hl : e + (2*A*e)*x ≤ D*x := by
    have h₁ := (div_le_iff₀ hx).mp (Nat.le_ceil (e/x))
    have h₂ := mul_le_mul_of_nonneg_right (Nat.le_ceil (2*A*e)) hx.le
    dsimp [D,l,a]
    rw [Nat.cast_add]
    linarith
  have hb : D*x ≤ e + c*x := by
    have h₁ := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_pos he hx).le) hx
    rw [add_mul,div_mul_cancel₀ _ hx.ne'] at h₁
    dsimp only [D,l,c]
    rw [Nat.cast_add]
    linarith
  refine ⟨l,?_,?_,?_⟩
  · have hy := mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ 1-A*x)
    have hz := mul_nonneg (by positivity : 0 ≤ A*e*x) (by linarith : 0 ≤ 1-2*A*x)
    change 1/D*e + A*x^2 ≤ x
    rw [← mul_div_right_comm,one_mul,← le_sub_iff_add_le,div_le_iff₀ hd]
    linarith
  · change B*x ≤ 1/D*s
    rw [← mul_div_right_comm,one_mul,le_div_iff₀ hd,mul_assoc,mul_comm x D]
    exact (mul_le_mul (le_max_right _ _) hb (by positivity) (le_max_left _ _)).trans hs''.le
  · have hD : D ≤ (1/x)^2 := by
      rw [div_pow,one_pow,le_div_iff₀ (by positivity : 0 < x^2),sq,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hb hx.le).trans ht'.le
    have hlog : log (1/x) ≤ Phase.rate x := by
      let y := log (1/x)
      change 1 < y at hw
      change y ≤ y^3 / log y
      rw [le_div_iff₀ (log_pos hw)]
      have hp : 0 < y := by linarith
      have h₁ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) hp.le
      have h₂ := pow_le_pow_right₀ hw.le (by decide : 2 ≤ 3)
      linarith
    have hlog' := log_le_log hd hD
    rw [log_pow,Nat.cast_ofNat] at hlog'
    exact hlog'.trans (by linarith)

theorem block_log {C : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hw : 1 < log (1/x)) (hc : log (n:ℝ) ≤ C * Phase.rate x)
    (hl : log (1+(l:ℝ)) ≤ 2 * Phase.rate x) :
    log ((d*(1*n)+n*(l*d):ℕ):ℝ) ≤ (log (d:ℝ)+C+2) * Phase.rate x := by
  rw [show d*(1*n)+n*(l*d) = d*n*(1+l) by ring,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    add_mul,add_mul]
  exact add_le_add (add_le_add (le_mul_of_one_le_right (log_natCast_nonneg _)
    (Phase.rate_at_least hw)) hc) hl

end BoundaryDomains.Plateau
