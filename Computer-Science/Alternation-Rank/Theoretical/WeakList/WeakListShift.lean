import Theoretical.WeakList.WeakListShiftModel
import Theoretical.Witness.WitnessProbability
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace NPOracle.WeakList

section DensityShift

/-- Nonnegative distribution shift (§A.5): if `h : Ω → [0, 1]`, `w = ν / μ`, and
`K = ∑ μ w²`, then `(∑ ν h)² ≤ K · (∑ μ h)`. -/
theorem nonneg_density_shift {Ω : Type} [Fintype Ω] (μ ν h : Ω → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (habs : ∀ x, μ x = 0 → ν x = 0)
    (hh0 : ∀ x, 0 ≤ h x) (hh1 : ∀ x, h x ≤ 1) :
    (∑ x : Ω, ν x * h x) ^ 2 ≤
      (∑ x : Ω, μ x * (ν x / μ x) ^ 2) * (∑ x : Ω, μ x * h x) := by
  let P := ∑ x : Ω, ν x * h x
  let K := ∑ x : Ω, μ x * (ν x / μ x) ^ 2
  let H := ∑ x : Ω, μ x * h x
  have hH2 : ∑ x : Ω, μ x * h x ^ 2 ≤ H :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by nlinarith [hh0 x, hh1 x]) (hμ x)
  have hP_eq : P = ∑ x : Ω, μ x * ((ν x / μ x) * h x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hz : μ x = 0
    · simp [hz, habs x hz]
    · rw [← mul_assoc, mul_div_cancel₀ _ hz]
  have hquad : ∀ t : ℝ, 0 ≤ K * t ^ 2 - 2 * P * t + ∑ x : Ω, μ x * h x ^ 2 := fun t => by
    have hnn : 0 ≤ ∑ x : Ω, μ x * (t * (ν x / μ x) - h x) ^ 2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _)
    have hexp : ∑ x : Ω, μ x * (t * (ν x / μ x) - h x) ^ 2 =
        K * t ^ 2 - 2 * P * t + ∑ x : Ω, μ x * h x ^ 2 := by
      dsimp only [K]; rw [hP_eq, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    linarith
  have hKnn : 0 ≤ K := Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _)
  have hHnn : 0 ≤ H := Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (hh0 x)
  by_cases hK0 : K = 0
  · have hq : ∀ t : ℝ, 0 ≤ K * t ^ 2 - 2 * P * t + H := fun t => by linarith [hquad t]
    change P ^ 2 ≤ K * H
    by_contra hlt
    have hPne : P ≠ 0 := fun h => by rw [h, zero_pow two_ne_zero] at hlt; nlinarith
    have := hq ((H + 1) / (2 * P))
    rw [hK0, zero_mul, zero_sub, show 2 * P * ((H + 1) / (2 * P)) = H + 1 from
      mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hPne)] at this
    linarith
  · have hKpos : 0 < K := lt_of_le_of_ne hKnn (Ne.symm hK0)
    have hq := hquad (P / K)
    have hsimp : K * (P / K) ^ 2 - 2 * P * (P / K) = -(P ^ 2 / K) := by field_simp [hKpos.ne']; ring
    have h1 : P ^ 2 / K ≤ H := by linarith
    have h2 : P ^ 2 ≤ H * K := (div_le_iff₀ hKpos).mp h1
    linarith

theorem clipUnit_bounds (x : ℝ) : -1 ≤ clipUnit x ∧ clipUnit x ≤ 1 := by
  unfold clipUnit
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem clipUnit_nonexpansive (x y : ℝ) : |clipUnit x - clipUnit y| ≤ |x - y| := by
  unfold clipUnit
  rw [abs_le]
  have hx1 : min 1 x ≤ 1 := min_le_left _ _
  have hxx : min 1 x ≤ x := min_le_right _ _
  have hy1 : min 1 y ≤ 1 := min_le_left _ _
  have hyy : min 1 y ≤ y := min_le_right _ _
  have h1 : x - y ≤ |x - y| := le_abs_self _
  have h2 : -(x - y) ≤ |x - y| := neg_le_abs _
  have h3 : min 1 x - min 1 y ≤ |x - y| := by
    rcases min_choice 1 y with h | h <;> rw [h] <;> linarith
  have h4 : min 1 y - min 1 x ≤ |x - y| := by
    rcases min_choice 1 x with h | h <;> rw [h] <;> linarith
  constructor
  · rcases max_choice (-1) (min 1 y) with h | h <;> rw [h] <;>
      linarith [le_max_left (-1) (min 1 x), le_max_right (-1) (min 1 x), abs_nonneg (x - y)]
  · rcases max_choice (-1) (min 1 x) with h | h <;> rw [h] <;>
      linarith [le_max_left (-1) (min 1 y), le_max_right (-1) (min 1 y), abs_nonneg (x - y)]

theorem boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> norm_num [boolSign]

/-- Pointwise inequality for clipping: `|x| - |T · clipUnit(x / T)| ≤ x² / T` for `T > 0`,
and in fact `|x - T · clipUnit(x / T)| ≤ x² / T` (actually `|x| - T ≤ x² / (4 T)` when `|x| ≥ T`
since `(|x| - 2T)² ≥ 0`!). -/
private theorem abs_sub_clip_scale_le (x T : ℝ) (hT : 0 < T) :
    |x - T * clipUnit (x / T)| ≤ x ^ 2 / (4 * T) := by
  have h1 : x / T ≤ 1 → -1 ≤ x / T → clipUnit (x / T) = x / T := fun hu hl => by
    unfold clipUnit; rw [min_eq_right hu, max_eq_right hl]
  by_cases hu : x / T ≤ 1
  · by_cases hl : -1 ≤ x / T
    · rw [h1 hu hl, mul_div_cancel₀ _ hT.ne', sub_self, abs_zero]
      positivity
    · push Not at hl
      have hx : x < -T := by rwa [div_lt_iff₀ hT, neg_one_mul] at hl
      have hc : clipUnit (x / T) = -1 := by
        unfold clipUnit; rw [min_eq_right (by linarith), max_eq_left hl.le]
      rw [hc, mul_neg_one, sub_neg_eq_add, abs_of_nonpos (by linarith)]
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (x + 2 * T)]
  · push Not at hu
    have hx : T < x := by rwa [lt_div_iff₀ hT, one_mul] at hu
    have hc : clipUnit (x / T) = 1 := by
      unfold clipUnit; rw [min_eq_left hu.le, max_eq_right (by norm_num)]
    rw [hc, mul_one, abs_of_nonneg (by linarith)]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x - 2 * T)]

/-- Clipped signed density transfer (§A.5): for `ν₀, ν₁ ≥ 0`, `ν = ν₀ + ν₁ ≪ μ`,
`w = ν / μ`, `f = (ν₀ - ν₁) / μ`, `K = ∑ μ w² > 0`, `∑ (ν₀ - ν₁) (-1)^B ≥ γ > 0`,
setting `T = 2 K / γ` and `g = clipUnit (f / T)` gives `∑ μ g (-1)^B ≥ γ² / (4 K)`. -/
theorem signed_density_clip_transfer {Ω : Type} [Fintype Ω]
    (μ ν₀ ν₁ : Ω → ℝ) (B : Ω → Bool) (γ : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν₀ : ∀ x, 0 ≤ ν₀ x) (hν₁ : ∀ x, 0 ≤ ν₁ x)
    (habs : ∀ x, μ x = 0 → ν₀ x + ν₁ x = 0)
    (hγ : 0 < γ)
    (hadv : γ ≤ ∑ x : Ω, (ν₀ x - ν₁ x) * boolSign (B x))
    (hKpos : 0 < ∑ x : Ω, μ x * ((ν₀ x + ν₁ x) / μ x) ^ 2) :
    let K := ∑ x : Ω, μ x * ((ν₀ x + ν₁ x) / μ x) ^ 2
    let T := 2 * K / γ
    let g := fun x => clipUnit (((ν₀ x - ν₁ x) / μ x) / T)
    γ ^ 2 / (4 * K) ≤ ∑ x : Ω, μ x * (g x * boolSign (B x)) := by
  intro K T g
  have hT : 0 < T := by positivity
  have hdiff : ∀ x : Ω,
      (ν₀ x - ν₁ x) * boolSign (B x) - T * (μ x * (g x * boolSign (B x))) ≤
        μ x * ((ν₀ x + ν₁ x) / μ x) ^ 2 / (4 * T) := by
    intro x
    let fx := (ν₀ x - ν₁ x) / μ x
    let wx := (ν₀ x + ν₁ x) / μ x
    have hfx : |fx| ≤ wx := by
      dsimp only [fx, wx]
      rw [abs_div, abs_of_nonneg (hμ x)]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [hν₀ x, hν₁ x], by linarith [hν₀ x, hν₁ x]⟩) (hμ x)
    have hmu_fx : ν₀ x - ν₁ x = μ x * fx := by
      dsimp only [fx]
      by_cases hz : μ x = 0
      · have hs := habs x hz
        rw [hz, zero_mul]; linarith [hν₀ x, hν₁ x]
      · exact (mul_div_cancel₀ _ hz).symm
    have hpt : (ν₀ x - ν₁ x) * boolSign (B x) - T * (μ x * (g x * boolSign (B x))) =
        μ x * ((fx - T * clipUnit (fx / T)) * boolSign (B x)) := by
      rw [hmu_fx]; dsimp only [g, fx]; ring
    rw [hpt]
    have h1 : (fx - T * clipUnit (fx / T)) * boolSign (B x) ≤ fx ^ 2 / (4 * T) := by
      calc (fx - T * clipUnit (fx / T)) * boolSign (B x)
          ≤ |(fx - T * clipUnit (fx / T)) * boolSign (B x)| := le_abs_self _
        _ = |fx - T * clipUnit (fx / T)| := by rw [abs_mul, abs_boolSign, mul_one]
        _ ≤ fx ^ 2 / (4 * T) := abs_sub_clip_scale_le fx T hT
    have h2 : fx ^ 2 ≤ wx ^ 2 := by
      rw [← sq_abs fx]; exact pow_le_pow_left₀ (abs_nonneg _) hfx 2
    calc μ x * ((fx - T * clipUnit (fx / T)) * boolSign (B x))
        ≤ μ x * (fx ^ 2 / (4 * T)) := mul_le_mul_of_nonneg_left h1 (hμ x)
      _ ≤ μ x * (wx ^ 2 / (4 * T)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2 (by positivity)) (hμ x)
      _ = μ x * wx ^ 2 / (4 * T) := by ring
  have hsum : (∑ x : Ω, (ν₀ x - ν₁ x) * boolSign (B x)) -
      T * (∑ x : Ω, μ x * (g x * boolSign (B x))) ≤ K / (4 * T) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, show K / (4 * T) = ∑ x : Ω, μ x * ((ν₀ x + ν₁ x) / μ x) ^ 2 / (4 * T) by
      dsimp only [K]; rw [div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => (div_eq_mul_inv _ _).symm]
    exact Finset.sum_le_sum fun x _ => hdiff x
  have hKT : K / (4 * T) = γ / 8 := by
    dsimp only [T]
    have hKne : K ≠ 0 := hKpos.ne'
    have hTne : T ≠ 0 := hT.ne'
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    field_simp [hγ.ne', hKne]; ring
  have hTg : γ / 2 ≤ T * (∑ x : Ω, μ x * (g x * boolSign (B x))) := by linarith
  rw [div_le_iff₀ (by positivity)]
  dsimp only [T] at hTg
  rw [div_mul_eq_mul_div, le_div_iff₀ hγ] at hTg
  nlinarith

/-- Relative-error ratio bound (§A.5): if `ν̂₀, ν̂₁, μ̂` approximate `ν₀, ν₁, μ` within
multiplicative factor `1 ± ξ` with `0 ≤ ξ < 1`, then
`|(ν̂₀ - ν̂₁)/μ̂ - (ν₀ - ν₁)/μ| ≤ 2 ξ / (1 - ξ) · (ν₀ + ν₁)/μ`. -/
theorem relative_error_ratio_bound (ν₀ ν₁ μ νh₀ νh₁ μh ξ : ℝ)
    (hν₀ : 0 ≤ ν₀) (hν₁ : 0 ≤ ν₁) (hμ : 0 < μ) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1)
    (e0 : (1 - ξ) * ν₀ ≤ νh₀ ∧ νh₀ ≤ (1 + ξ) * ν₀)
    (e1 : (1 - ξ) * ν₁ ≤ νh₁ ∧ νh₁ ≤ (1 + ξ) * ν₁)
    (em : (1 - ξ) * μ ≤ μh ∧ μh ≤ (1 + ξ) * μ) :
    |(νh₀ - νh₁) / μh - (ν₀ - ν₁) / μ| ≤ (2 * ξ / (1 - ξ)) * ((ν₀ + ν₁) / μ) := by
  have h1m : 0 < 1 - ξ := by linarith
  have hμh : 0 < μh := by nlinarith
  have hnum : |(νh₀ - νh₁) * μ - (ν₀ - ν₁) * μh| ≤ 2 * ξ * (ν₀ + ν₁) * μ := by
    rw [show (νh₀ - νh₁) * μ - (ν₀ - ν₁) * μh =
      (νh₀ * μ - ν₀ * μh) - (νh₁ * μ - ν₁ * μh) by ring]
    have ha : |νh₀ * μ - ν₀ * μh| ≤ 2 * ξ * ν₀ * μ := abs_le.mpr
      ⟨by nlinarith [e0.1, em.2], by nlinarith [e0.2, em.1]⟩
    have hb : |νh₁ * μ - ν₁ * μh| ≤ 2 * ξ * ν₁ * μ := abs_le.mpr
      ⟨by nlinarith [e1.1, em.2], by nlinarith [e1.2, em.1]⟩
    calc |(νh₀ * μ - ν₀ * μh) - (νh₁ * μ - ν₁ * μh)|
        ≤ |νh₀ * μ - ν₀ * μh| + |νh₁ * μ - ν₁ * μh| := abs_sub _ _
      _ ≤ 2 * ξ * ν₀ * μ + 2 * ξ * ν₁ * μ := by linarith
      _ = 2 * ξ * (ν₀ + ν₁) * μ := by ring
  rw [div_sub_div _ _ hμh.ne' hμ.ne', mul_comm μh (ν₀ - ν₁), abs_div, abs_of_pos (mul_pos hμh hμ),
    show (2 * ξ / (1 - ξ)) * ((ν₀ + ν₁) / μ) = (2 * ξ * (ν₀ + ν₁) * μ) / (((1 - ξ) * μ) * μ) by
      field_simp [h1m.ne', hμ.ne']]
  calc |(νh₀ - νh₁) * μ - (ν₀ - ν₁) * μh| / (μh * μ)
      ≤ (2 * ξ * (ν₀ + ν₁) * μ) / (μh * μ) := div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ (2 * ξ * (ν₀ + ν₁) * μ) / (((1 - ξ) * μ) * μ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right em.1 hμ.le)

/-- Approximate clipped density transfer with estimator failure mass `ζ` and rounding
error `ε_round` (§A.5): preserves correlation at least `γ² / (16 K)`. -/
theorem signed_density_approx_rounding {Ω : Type} [Fintype Ω]
    (μ ν₀ ν₁ fh : Ω → ℝ) (B : Ω → Bool) (good : Ω → Prop) [DecidablePred good]
    (γ ξ ζ : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (_hμ1 : ∑ x : Ω, μ x = 1)
    (hν₀ : ∀ x, 0 ≤ ν₀ x) (hν₁ : ∀ x, 0 ≤ ν₁ x)
    (hν1 : ∑ x : Ω, (ν₀ x + ν₁ x) = 1)
    (habs : ∀ x, μ x = 0 → ν₀ x + ν₁ x = 0)
    (hγ : 0 < γ)
    (hadv : γ ≤ ∑ x : Ω, (ν₀ x - ν₁ x) * boolSign (B x))
    (hKpos : 0 < ∑ x : Ω, μ x * ((ν₀ x + ν₁ x) / μ x) ^ 2)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1 / 4) (hξγ : ξ ≤ γ / 100)
    (hgood : ∀ x, good x → |fh x - (ν₀ x - ν₁ x) / μ x| ≤ (2 * ξ / (1 - ξ)) * ((ν₀ x + ν₁ x) / μ x))
    (_hζ0 : 0 ≤ ζ)
    (hbad : (∑ x : Ω, if good x then 0 else μ x) ≤ ζ)
    (hζ : ζ ≤ γ ^ 2 / (200 * ∑ x : Ω, μ x * ((ν₀ x + ν₁ x) / μ x) ^ 2)) :
    let K := ∑ x : Ω, μ x * ((ν₀ x + ν₁ x) / μ x) ^ 2
    let T := 2 * K / γ
    let gh := fun x => clipUnit (fh x / T)
    γ ^ 2 / (16 * K) ≤ ∑ x : Ω, μ x * (gh x * boolSign (B x)) := by
  classical
  intro K T gh
  have hT : 0 < T := by positivity
  let g := fun x => clipUnit (((ν₀ x - ν₁ x) / μ x) / T)
  have hexact : γ ^ 2 / (4 * K) ≤ ∑ x : Ω, μ x * (g x * boolSign (B x)) :=
    signed_density_clip_transfer μ ν₀ ν₁ B γ hμ hν₀ hν₁ habs hγ hadv hKpos
  have herr_sum : ∑ x : Ω, μ x * (g x * boolSign (B x)) - ∑ x : Ω, μ x * (gh x * boolSign (B x)) ≤
      (2 * ξ / (1 - ξ)) / T + 2 * ζ := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ x : Ω, μ x * (g x * boolSign (B x)) - μ x * (gh x * boolSign (B x)) ≤
        ((2 * ξ / (1 - ξ)) / T) * (ν₀ x + ν₁ x) + 2 * (if good x then 0 else μ x) := by
      intro x
      have hbd : μ x * (g x * boolSign (B x)) - μ x * (gh x * boolSign (B x)) ≤ μ x * |gh x - g x| := by
        rw [show μ x * (g x * boolSign (B x)) - μ x * (gh x * boolSign (B x)) =
          μ x * ((g x - gh x) * boolSign (B x)) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (hμ x)
        calc (g x - gh x) * boolSign (B x) ≤ |(g x - gh x) * boolSign (B x)| := le_abs_self _
          _ = |gh x - g x| := by rw [abs_mul, abs_boolSign, mul_one, abs_sub_comm]
      by_cases hg : good x
      · rw [ite_eq_left hg, mul_zero, add_zero]
        have hlip : |gh x - g x| ≤ |fh x - (ν₀ x - ν₁ x) / μ x| / T := by
          dsimp only [gh, g]
          calc |clipUnit (fh x / T) - clipUnit (((ν₀ x - ν₁ x) / μ x) / T)|
              ≤ |fh x / T - ((ν₀ x - ν₁ x) / μ x) / T| := clipUnit_nonexpansive _ _
            _ = |fh x - (ν₀ x - ν₁ x) / μ x| / T := by rw [← sub_div, abs_div, abs_of_pos hT]
        have hmu_w : μ x * ((ν₀ x + ν₁ x) / μ x) = ν₀ x + ν₁ x := by
          by_cases hz : μ x = 0
          · rw [hz, zero_mul, habs x hz]
          · exact mul_div_cancel₀ _ hz
        have h1m : 0 < 1 - ξ := by linarith
        calc μ x * (g x * boolSign (B x)) - μ x * (gh x * boolSign (B x))
            ≤ μ x * |gh x - g x| := hbd
          _ ≤ μ x * (|fh x - (ν₀ x - ν₁ x) / μ x| / T) := mul_le_mul_of_nonneg_left hlip (hμ x)
          _ ≤ μ x * (((2 * ξ / (1 - ξ)) * ((ν₀ x + ν₁ x) / μ x)) / T) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hgood x hg) hT.le) (hμ x)
          _ = ((2 * ξ / (1 - ξ)) / T) * (μ x * ((ν₀ x + ν₁ x) / μ x)) := by ring
          _ = ((2 * ξ / (1 - ξ)) / T) * (ν₀ x + ν₁ x) := by rw [hmu_w]
      · rw [ite_eq_right hg]
        have h1m : 0 < 1 - ξ := by linarith
        have hc1 := clipUnit_bounds (fh x / T)
        have hc2 := clipUnit_bounds (((ν₀ x - ν₁ x) / μ x) / T)
        have hdiff2 : |gh x - g x| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hnn : 0 ≤ ((2 * ξ / (1 - ξ)) / T) * (ν₀ x + ν₁ x) := by
          have := hν₀ x; have := hν₁ x; positivity
        nlinarith [hμ x]
    calc ∑ x : Ω, (μ x * (g x * boolSign (B x)) - μ x * (gh x * boolSign (B x)))
        ≤ ∑ x : Ω, (((2 * ξ / (1 - ξ)) / T) * (ν₀ x + ν₁ x) + 2 * (if good x then 0 else μ x)) :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = ((2 * ξ / (1 - ξ)) / T) * (∑ x : Ω, (ν₀ x + ν₁ x)) + 2 * ∑ x : Ω, (if good x then 0 else μ x) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (2 * ξ / (1 - ξ)) / T + 2 * ζ := by rw [hν1, mul_one]; linarith
  have hterm1 : (2 * ξ / (1 - ξ)) / T ≤ γ ^ 2 / (75 * K) := by
    have h1m : (3 : ℝ) / 4 ≤ 1 - ξ := by linarith
    have h1 : 2 * ξ / (1 - ξ) ≤ 8 * γ / 300 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2 : (2 * ξ / (1 - ξ)) / T ≤ (8 * γ / 300) / T := div_le_div_of_nonneg_right h1 hT.le
    have hKne : K ≠ 0 := hKpos.ne'
    have heq : (8 * γ / 300) / T = γ ^ 2 / (75 * K) := by
      dsimp only [T]; rw [div_eq_div_iff (by positivity) (by positivity)]
      rw [mul_div_assoc', eq_div_iff hγ.ne']; ring
    linarith
  have h1 : γ ^ 2 / (16 * K) + γ ^ 2 / (75 * K) + 2 * (γ ^ 2 / (200 * K)) ≤ γ ^ 2 / (4 * K) := by
    have hnn : 0 ≤ γ ^ 2 / K := by positivity
    have : γ ^ 2 / (16 * K) + γ ^ 2 / (75 * K) + 2 * (γ ^ 2 / (200 * K)) =
        (1 / 16 + 1 / 75 + 1 / 100) * (γ ^ 2 / K) := by ring
    have : γ ^ 2 / (4 * K) = (1 / 4) * (γ ^ 2 / K) := by ring
    nlinarith
  linarith [hζ]

end DensityShift

section GoldreichLevin

private theorem boolInner_xor {k : Nat} (x y z : Fin k → Bool) :
    boolInner (fun i => xor (x i) (y i)) z = xor (boolInner x z) (boolInner y z) := by
  unfold boolInner
  have hpt : ∀ i : Fin k, (xor (x i) (y i) && z i) = xor (x i && z i) (y i && z i) := fun i => by
    cases x i <;> cases y i <;> cases z i <;> rfl
  simp_rw [hpt]
  induction (Finset.univ : Finset (Fin k)) using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.fold_insert ha, Finset.fold_insert ha, ih]
    cases x a && z a <;> cases y a && z a <;> cases s.fold xor false (fun i => x i && z i) <;>
      cases s.fold xor false (fun i => y i && z i) <;> rfl

private theorem fold_xor_eq_false {ι : Type} (s : Finset ι) (f : ι → Bool)
    (h : ∀ x ∈ s, f x = false) : s.fold xor false f = false := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, h a (Finset.mem_insert_self a s),
      ih fun x hx => h x (Finset.mem_insert_of_mem hx)]
    rfl

private theorem fold_xor_comm_fun {ι : Type} (s : Finset ι) (f g : ι → Bool) :
    s.fold xor false (fun x => xor (f x) (g x)) = xor (s.fold xor false f) (s.fold xor false g) := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.fold_insert ha, Finset.fold_insert ha, ih]
    cases f a <;> cases g a <;> cases s.fold xor false f <;> cases s.fold xor false g <;> rfl

private theorem boolInner_flipBit {k : Nat} (x z : Fin k → Bool) (i : Fin k) :
    boolInner (flipBit x i) z = xor (boolInner x z) (z i) := by
  let ei : Fin k → Bool := fun j => decide (j = i)
  have hf : flipBit x i = fun j => xor (x j) (ei j) := by
    funext j; dsimp only [flipBit, ei]
    by_cases h : j = i <;> cases x j <;> simp [h]
  rw [hf, boolInner_xor]
  congr 1
  unfold boolInner
  rw [← Finset.insert_erase (Finset.mem_univ i), Finset.fold_insert (Finset.notMem_erase i _),
    fold_xor_eq_false _ _ fun j hj => by simp [ei, (Finset.mem_erase.mp hj).1]]
  simp [ei]

private theorem boolInner_subsetXor {ℓ k : Nat} (v : Fin ℓ → Fin k → Bool)
    (S : Finset (Fin ℓ)) (z : Fin k → Bool) :
    boolInner (subsetXor v S) z = S.fold xor false fun j => boolInner (v j) z := by
  induction S using Finset.induction with
  | empty =>
    rw [Finset.fold_empty]
    exact fold_xor_eq_false _ _ fun i _ => by simp [subsetXor]
  | insert a s ha ih =>
    have hpt : subsetXor v (insert a s) = fun i => xor (v a i) (subsetXor v s i) := by
      funext i; unfold subsetXor; rw [Finset.fold_insert ha]
    rw [hpt, boolInner_xor, ih, Finset.fold_insert ha]

private theorem boolSign_xor (a b : Bool) : boolSign (xor a b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> norm_num [boolSign]

private theorem fold_xor_erase {ι : Type} [DecidableEq ι] (s : Finset ι) {a : ι}
    (ha : a ∈ s) (f : ι → Bool) :
    s.fold xor false f = xor (f a) ((s.erase a).fold xor false f) := by
  conv_lhs => rw [← Finset.insert_erase ha]
  rw [Finset.fold_insert (Finset.notMem_erase a s)]

/-- Marginal uniformity of `subsetXor v S` for nonempty `S`. -/
theorem subsetXor_uniform {ℓ k : Nat} {S : Finset (Fin ℓ)} (hS : S.Nonempty)
    (y : Fin k → Bool) :
    eventCount (Fin ℓ → Fin k → Bool) (fun v => subsetXor v S = y) * Fintype.card (Fin k → Bool) =
      Fintype.card (Fin ℓ → Fin k → Bool) := by
  obtain ⟨a, ha⟩ := hS
  let e : (Fin ℓ → Fin k → Bool) ≃ ((Fin k → Bool) × ({j : Fin ℓ // j ≠ a} → Fin k → Bool)) :=
    { toFun := fun v => (subsetXor v S, fun j => v j.1)
      invFun := fun p j => if hj : j = a then
        fun i => xor (p.1 i) ((S.erase a).fold xor false fun u => if hu : u = a then false else p.2 ⟨u, hu⟩ i)
        else p.2 ⟨j, hj⟩
      left_inv := fun v => by
        funext j i; dsimp only
        by_cases hj : j = a
        · subst hj; rw [dite_eq_left rfl]
          unfold subsetXor; rw [fold_xor_erase S ha]
          have heq : (S.erase j).fold xor false (fun u => if hu : u = j then false else v u i) =
              (S.erase j).fold xor false (fun u => v u i) := by
            refine Finset.fold_congr fun u hu => ?_
            exact dite_eq_right (Finset.mem_erase.mp hu).1
          rw [heq]; cases v j i <;> cases (S.erase j).fold xor false (fun u => v u i) <;> rfl
        · rw [dite_eq_right hj]
      right_inv := fun ⟨x, w⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun j => funext fun i => ?_)
        · unfold subsetXor; dsimp only; rw [fold_xor_erase S ha, dite_eq_left rfl]
          have heq : (S.erase a).fold xor false (fun u =>
              (if hu : u = a then fun i => xor (x i) ((S.erase a).fold xor false fun u => if hu : u = a then false else w ⟨u, hu⟩ i)
                else w ⟨u, hu⟩) i) =
              (S.erase a).fold xor false (fun u => if hu : u = a then false else w ⟨u, hu⟩ i) := by
            refine Finset.fold_congr fun u hu => ?_
            have hua := (Finset.mem_erase.mp hu).1
            rw [dite_eq_right hua, dite_eq_right hua]
          rw [heq]
          set rest := (S.erase a).fold xor false fun u => if hu : u = a then false else w ⟨u, hu⟩ i
          cases x i <;> cases rest <;> rfl
        · dsimp only; rw [dite_eq_right j.2] }
  have hc1 : eventCount (Fin ℓ → Fin k → Bool) (fun v => subsetXor v S = y) =
      Fintype.card ({j : Fin ℓ // j ≠ a} → Fin k → Bool) := by
    classical
    rw [eventCount_card]
    refine (Nat.card_congr (Equiv.subtypeEquiv e (q := fun p => p.1 = y) fun _ => Iff.rfl)).trans ?_
    rw [Nat.card_eq_fintype_card]
    refine Fintype.card_congr
      { toFun := fun p => p.1.2
        invFun := fun w => ⟨(y, w), rfl⟩
        left_inv := fun ⟨⟨x, w⟩, hx⟩ => by dsimp only at hx; subst hx; rfl
        right_inv := fun _ => rfl }
  have hc2 := Fintype.card_congr e
  rw [Fintype.card_prod] at hc2
  rw [hc1, hc2, Nat.mul_comm]

/-- Pairwise independence of `subsetXor v S` and `subsetXor v T` for distinct nonempty `S, T`. -/
theorem goldreich_levin_pairwise_indep {ℓ k : Nat} {S T : Finset (Fin ℓ)}
    (hS : S.Nonempty) (hT : T.Nonempty) (hne : S ≠ T) (y₁ y₂ : Fin k → Bool) :
    eventCount (Fin ℓ → Fin k → Bool) (fun v => subsetXor v S = y₁ ∧ subsetXor v T = y₂) *
      (Fintype.card (Fin k → Bool)) ^ 2 = Fintype.card (Fin ℓ → Fin k → Bool) := by
  have hex : ∃ a b : Fin ℓ, a ≠ b ∧
      ((a ∈ S ∧ a ∉ T ∧ b ∈ T) ∨ (a ∈ T ∧ a ∉ S ∧ b ∈ S)) := by
    by_cases hsub : S ⊆ T
    · have hss : ¬ T ⊆ S := fun h => hne (Finset.Subset.antisymm hsub h)
      obtain ⟨a, haT, haS⟩ := Finset.not_subset.mp hss
      obtain ⟨b, hbS⟩ := hS
      exact ⟨a, b, fun e => haS (e ▸ hbS), Or.inr ⟨haT, haS, hbS⟩⟩
    · obtain ⟨a, haS, haT⟩ := Finset.not_subset.mp hsub
      obtain ⟨b, hbT⟩ := hT
      exact ⟨a, b, fun e => haT (e ▸ hbT), Or.inl ⟨haS, haT, hbT⟩⟩
  have haux : ∀ (A B : Finset (Fin ℓ)) (z₁ z₂ : Fin k → Bool) (a b : Fin ℓ),
      a ≠ b → a ∈ A → a ∉ B → b ∈ B →
      eventCount (Fin ℓ → Fin k → Bool) (fun v => subsetXor v A = z₁ ∧ subsetXor v B = z₂) *
        (Fintype.card (Fin k → Bool)) ^ 2 = Fintype.card (Fin ℓ → Fin k → Bool) := by
    intro A B z₁ z₂ a b hab haA haB hbB
    let Rest := {j : Fin ℓ // j ≠ a ∧ j ≠ b}
    let valB (w : Rest → Fin k → Bool) (x₂ : Fin k → Bool) (i : Fin k) : Bool :=
      xor (x₂ i) ((B.erase b).fold xor false fun u =>
        if hu : u ≠ a ∧ u ≠ b then w ⟨u, hu⟩ i else false)
    let valA (w : Rest → Fin k → Bool) (x₁ x₂ : Fin k → Bool) (i : Fin k) : Bool :=
      xor (x₁ i) ((A.erase a).fold xor false fun u =>
        if u = b then valB w x₂ i else if hr : u ≠ a ∧ u ≠ b then w ⟨u, hr⟩ i else false)
    let e : (Fin ℓ → Fin k → Bool) ≃ ((Fin k → Bool) × (Fin k → Bool) × (Rest → Fin k → Bool)) :=
      { toFun := fun v => (subsetXor v A, subsetXor v B, fun j => v j.1)
        invFun := fun ⟨x₁, x₂, w⟩ j =>
          if j = a then valA w x₁ x₂ else if j = b then valB w x₂ else
            if hr : j ≠ a ∧ j ≠ b then w ⟨j, hr⟩ else fun _ => false
        left_inv := fun v => by
          have hvb : ∀ i, valB (fun j => v j.1) (subsetXor v B) i = v b i := fun i => by
            dsimp only [valB, subsetXor]; rw [fold_xor_erase B hbB]
            have hc : (B.erase b).fold xor false (fun u => if hu : u ≠ a ∧ u ≠ b then v u i else false) =
                (B.erase b).fold xor false (fun u => v u i) :=
              Finset.fold_congr fun u hu => dite_eq_left
                ⟨fun e => haB (e ▸ (Finset.mem_erase.mp hu).2), (Finset.mem_erase.mp hu).1⟩
            rw [hc]; cases v b i <;> cases (B.erase b).fold xor false (fun u => v u i) <;> rfl
          funext j i; dsimp only
          by_cases hja : j = a
          · subst hja; rw [ite_eq_left rfl]; dsimp only [valA, subsetXor]; rw [fold_xor_erase A haA]
            have hc : (A.erase j).fold xor false (fun u => if u = b then valB (fun r => v r.1) (subsetXor v B) i
                else if hr : u ≠ j ∧ u ≠ b then v u i else false) =
                (A.erase j).fold xor false (fun u => v u i) := by
              refine Finset.fold_congr fun u hu => ?_
              by_cases hub : u = b
              · subst hub; rw [ite_eq_left rfl, hvb i]
              · rw [ite_eq_right hub, dite_eq_left ⟨(Finset.mem_erase.mp hu).1, hub⟩]
            rw [hc]; cases v j i <;> cases (A.erase j).fold xor false (fun u => v u i) <;> rfl
          · rw [ite_eq_right hja]
            by_cases hjb : j = b
            · subst hjb; rw [ite_eq_left rfl, hvb i]
            · rw [ite_eq_right hjb, dite_eq_left ⟨hja, hjb⟩]
        right_inv := fun ⟨x₁, x₂, w⟩ => by
          have hsb : ∀ i, (B.fold xor false fun u =>
              (if u = a then valA w x₁ x₂ else if u = b then valB w x₂ else
                if hr : u ≠ a ∧ u ≠ b then w ⟨u, hr⟩ else fun _ => false) i) = x₂ i := fun i => by
            rw [fold_xor_erase B hbB, ite_eq_right hab.symm, ite_eq_left rfl]
            have hc : (B.erase b).fold xor false (fun u =>
                (if u = a then valA w x₁ x₂ else if u = b then valB w x₂ else
                  if hr : u ≠ a ∧ u ≠ b then w ⟨u, hr⟩ else fun _ => false) i) =
                (B.erase b).fold xor false (fun u => if hu : u ≠ a ∧ u ≠ b then w ⟨u, hu⟩ i else false) := by
              refine Finset.fold_congr fun u hu => ?_
              have hua : u ≠ a := fun e => haB (e ▸ (Finset.mem_erase.mp hu).2)
              have hub : u ≠ b := (Finset.mem_erase.mp hu).1
              rw [ite_eq_right hua, ite_eq_right hub, dite_eq_left ⟨hua, hub⟩, dite_eq_left ⟨hua, hub⟩]
            rw [hc]; dsimp only [valB]
            set r := (B.erase b).fold xor false (fun u => if hu : u ≠ a ∧ u ≠ b then w ⟨u, hu⟩ i else false)
            cases x₂ i <;> cases r <;> rfl
          refine Prod.ext (funext fun i => ?_) (Prod.ext (funext hsb) (funext fun j => funext fun i => ?_))
          · unfold subsetXor; dsimp only; rw [fold_xor_erase A haA, ite_eq_left rfl]
            have hc : (A.erase a).fold xor false (fun u =>
                (if u = a then valA w x₁ x₂ else if u = b then valB w x₂ else
                  if hr : u ≠ a ∧ u ≠ b then w ⟨u, hr⟩ else fun _ => false) i) =
                (A.erase a).fold xor false (fun u => if u = b then valB w x₂ i else
                  if hr : u ≠ a ∧ u ≠ b then w ⟨u, hr⟩ i else false) := by
              refine Finset.fold_congr fun u hu => ?_
              rw [ite_eq_right (Finset.mem_erase.mp hu).1]
              by_cases hub : u = b
              · simp [hub]
              · have hua := (Finset.mem_erase.mp hu).1
                rw [ite_eq_right hub, ite_eq_right hub, dite_eq_left ⟨hua, hub⟩, dite_eq_left ⟨hua, hub⟩]
            rw [hc]; dsimp only [valA]
            set r := (A.erase a).fold xor false (fun u => if u = b then valB w x₂ i else
              if hr : u ≠ a ∧ u ≠ b then w ⟨u, hr⟩ i else false)
            cases x₁ i <;> cases r <;> rfl
          · dsimp only; rw [ite_eq_right j.2.1, ite_eq_right j.2.2, dite_eq_left j.2] }
    have hc1 : eventCount (Fin ℓ → Fin k → Bool) (fun v => subsetXor v A = z₁ ∧ subsetXor v B = z₂) =
        Fintype.card (Rest → Fin k → Bool) := by
      rw [eventCount_card]
      refine (Nat.card_congr (Equiv.subtypeEquiv e (q := fun p => p.1 = z₁ ∧ p.2.1 = z₂) fun _ => Iff.rfl)).trans ?_
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_congr
        { toFun := fun p => p.1.2.2
          invFun := fun w => ⟨(z₁, z₂, w), ⟨rfl, rfl⟩⟩
          left_inv := fun ⟨⟨x₁, x₂, w⟩, ⟨h1, h2⟩⟩ => by dsimp only at h1 h2; subst h1; subst h2; rfl
          right_inv := fun _ => rfl }
    have hc2 := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_prod] at hc2
    rw [hc1, hc2, sq]; ring
  rcases hex with ⟨a, b, hab, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
  · exact haux S T y₁ y₂ a b hab h1 h2 h3
  · rw [show eventCount (Fin ℓ → Fin k → Bool) (fun v => subsetXor v S = y₁ ∧ subsetXor v T = y₂) =
        eventCount (Fin ℓ → Fin k → Bool) (fun v => subsetXor v T = y₂ ∧ subsetXor v S = y₁) by
      unfold eventCount; congr 1; ext v; simp [and_comm]]
    exact haux T S y₂ y₁ a b hab h1 h2 h3

/-- Generic pairwise-independent sum expectation over a finite product space for
`±1`-valued (or real-valued) random variables `f_s : α → ℝ`. -/
theorem pairwise_sign_chebyshev {Ω ι : Type} [Fintype Ω] [Nonempty Ω]
    (s : Finset ι) (X : ι → Ω → ℝ) (τ : ℝ)
    (hτ : 0 < τ)
    (hmean : ∀ i ∈ s, τ * Fintype.card Ω ≤ ∑ ω : Ω, X i ω)
    (hsq : ∀ i ∈ s, ∀ ω : Ω, X i ω ^ 2 ≤ 1)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      (∑ ω : Ω, X i ω * X j ω) * Fintype.card Ω = (∑ ω : Ω, X i ω) * (∑ ω : Ω, X j ω)) :
    (eventCount Ω (fun ω => ∑ i ∈ s, X i ω ≤ 0) : ℝ) * (τ ^ 2 * s.card) ≤
      Fintype.card Ω := by
  classical
  have hN : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  let μ (i : ι) : ℝ := (∑ ω : Ω, X i ω) / Fintype.card Ω
  have hsum_μ : ∀ i ∈ s, ∑ ω : Ω, (X i ω - μ i) = 0 := fun i _ => by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      show (Fintype.card Ω : ℝ) * μ i = ∑ ω : Ω, X i ω from mul_div_cancel₀ _ hN.ne', sub_self]
  have hvar_i : ∀ i ∈ s, ∑ ω : Ω, (X i ω - μ i) ^ 2 ≤ Fintype.card Ω := fun i hi => by
    calc ∑ ω : Ω, (X i ω - μ i) ^ 2
        = ∑ ω : Ω, (X i ω ^ 2 - 2 * μ i * X i ω + μ i ^ 2) :=
          Finset.sum_congr rfl fun ω _ => by ring
      _ = (∑ ω : Ω, X i ω ^ 2) - (Fintype.card Ω : ℝ) * μ i ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul,
            show ∑ ω : Ω, X i ω = Fintype.card Ω * μ i from (mul_div_cancel₀ _ hN.ne').symm]
          ring
      _ ≤ ∑ ω : Ω, (1 : ℝ) := by
          have := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hsq i hi ω
          nlinarith [sq_nonneg (μ i)]
      _ = Fintype.card Ω := by simp
  have hcov : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∑ ω : Ω, (X i ω - μ i) * (X j ω - μ j) = 0 := fun i hi j hj hij => by
    calc ∑ ω : Ω, (X i ω - μ i) * (X j ω - μ j)
        = (∑ ω : Ω, X i ω * X j ω) - μ j * (∑ ω : Ω, X i ω) - μ i * (∑ ω : Ω, X j ω) +
          Fintype.card Ω * μ i * μ j := by
          simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ = 0 := by
          have hp := hpair i hi j hj hij
          have hxy : ∑ ω : Ω, X i ω * X j ω = (∑ ω : Ω, X i ω) * (∑ ω : Ω, X j ω) / Fintype.card Ω :=
            eq_div_of_mul_eq hN.ne' hp
          rw [hxy]; dsimp only [μ]; field_simp [hN.ne']; ring
  have hvar_sum : ∑ ω : Ω, (∑ i ∈ s, (X i ω - μ i)) ^ 2 ≤ s.card * Fintype.card Ω := by
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ i ∈ s, ∑ ω : Ω, ∑ j ∈ s, (X i ω - μ i) * (X j ω - μ j)
        = ∑ i ∈ s, ∑ j ∈ s, ∑ ω : Ω, (X i ω - μ i) * (X j ω - μ j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i ∈ s, ∑ ω : Ω, (X i ω - μ i) ^ 2 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.sum_eq_single i (fun j hj hij => hcov i hi j hj hij.symm) fun h => (h hi).elim]
          exact Finset.sum_congr rfl fun ω _ => (sq _).symm
      _ ≤ ∑ _i ∈ s, (Fintype.card Ω : ℝ) := Finset.sum_le_sum hvar_i
      _ = s.card * Fintype.card Ω := by simp
  have hμ_ge : ∀ i ∈ s, τ ≤ μ i := fun i hi => (le_div_iff₀ hN).mpr (hmean i hi)
  have hsum_μ_ge : s.card * τ ≤ ∑ i ∈ s, μ i := by
    calc (s.card : ℝ) * τ = ∑ _i ∈ s, τ := by simp
      _ ≤ ∑ i ∈ s, μ i := Finset.sum_le_sum hμ_ge
  let bad := Finset.univ.filter fun ω : Ω => ∑ i ∈ s, X i ω ≤ 0
  have hmarkov : (bad.card : ℝ) * (s.card * τ) ^ 2 ≤ ∑ ω : Ω, (∑ i ∈ s, (X i ω - μ i)) ^ 2 := by
    calc (bad.card : ℝ) * (s.card * τ) ^ 2
        = ∑ _ω ∈ bad, (s.card * τ) ^ 2 := by simp
      _ ≤ ∑ ω ∈ bad, (∑ i ∈ s, (X i ω - μ i)) ^ 2 := by
          refine Finset.sum_le_sum fun ω hω => ?_
          have hle0 : ∑ i ∈ s, X i ω ≤ 0 := (Finset.mem_filter.mp hω).2
          rw [Finset.sum_sub_distrib]
          have hd : s.card * τ ≤ (∑ i ∈ s, μ i) - (∑ i ∈ s, X i ω) := by linarith
          nlinarith [sq_nonneg ((∑ i ∈ s, μ i) - (∑ i ∈ s, X i ω) - s.card * τ),
            mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) hτ.le]
      _ ≤ ∑ ω : Ω, (∑ i ∈ s, (X i ω - μ i)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun ω => sq_nonneg _
  have hbad_eq : (eventCount Ω (fun ω => ∑ i ∈ s, X i ω ≤ 0) : ℝ) = bad.card := by
    unfold eventCount; congr 2
  rw [hbad_eq]
  by_cases hs : s.card = 0
  · simp [hs]
  · have hsc : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    have hcomb := hmarkov.trans hvar_sum
    nlinarith

/-- Single-batch Goldreich–Levin per-bit failure bound (§A.5): for a randomized
predictor `P` with correlation `≥ τ > 0`, and `2^ℓ - 1 ≥ 8 k / τ²`, the true
inner-product guess `b_j = ⟨v_j, z⟩` mispredicts bit `i` with probability `≤ 1 / (8 k)`. -/
theorem goldreich_levin_bit_error {ℓ k : Nat} {R : Type} [Fintype R] [Nonempty R]
    (P : (Fin k → Bool) → R → Bool) (z : Fin k → Bool) (τ : ℝ)
    (hτ : 0 < τ) (hcorr : τ * Fintype.card ((Fin k → Bool) × R) ≤
      ∑ p : (Fin k → Bool) × R, boolSign (xor (P p.1 p.2) (boolInner p.1 z)))
    (i : Fin k) :
    let M : Nat := 2 ^ ℓ - 1
    let Ω := (Fin ℓ → Fin k → Bool) × (Finset (Fin ℓ) → R)
    (eventCount Ω (fun ω =>
      glPredictBit (fun S j => P (flipBit (subsetXor ω.1 S) j) (ω.2 S))
        (fun j => boolInner (ω.1 j) z) i ≠ z i) : ℝ) * (τ ^ 2 * M) ≤
      Fintype.card Ω := by
  intro M Ω
  let ne : Finset (Finset (Fin ℓ)) := Finset.univ.filter Finset.Nonempty
  have hne_card : ne.card = M := by
    have hall : (Finset.univ : Finset (Finset (Fin ℓ))).card = ne.card + 1 := by
      have h1 : (Finset.univ : Finset (Finset (Fin ℓ))) = insert ∅ ne := by
        ext S; simp only [Finset.mem_univ, Finset.mem_insert, ne, Finset.mem_filter, true_and,
          Finset.nonempty_iff_ne_empty, true_iff]; exact em (S = ∅)
      rw [h1, Finset.card_insert_of_notMem (by simp [ne])]
    have hu : (Finset.univ : Finset (Finset (Fin ℓ))).card = 2 ^ ℓ := by
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    have hpos : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
    omega
  let X (S : Finset (Fin ℓ)) (ω : Ω) : ℝ :=
    boolSign (xor (xor (P (flipBit (subsetXor ω.1 S) i) (ω.2 S))
      (S.fold xor false fun j => boolInner (ω.1 j) z)) (z i))
  have hX_eq : ∀ S ω, X S ω =
      boolSign (xor (P (flipBit (subsetXor ω.1 S) i) (ω.2 S))
        (boolInner (flipBit (subsetXor ω.1 S) i) z)) := fun S ω => by
    dsimp only [X]
    rw [boolInner_flipBit, boolInner_subsetXor]
    congr 1
    cases P (flipBit (subsetXor ω.1 S) i) (ω.2 S) <;>
      cases S.fold xor false (fun j => boolInner (ω.1 j) z) <;> cases z i <;> rfl
  let g (x : Fin k → Bool) : ℝ := ∑ r : R, boolSign (xor (P (flipBit x i) r) (boolInner (flipBit x i) z))
  have hg_sum : τ * (Fintype.card (Fin k → Bool) * Fintype.card R) ≤ ∑ x : Fin k → Bool, g x := by
    let fl : (Fin k → Bool) ≃ (Fin k → Bool) :=
      { toFun := fun x => flipBit x i
        invFun := fun x => flipBit x i
        left_inv := fun x => by funext j; dsimp only [flipBit]; by_cases h : j = i <;> simp [h]
        right_inv := fun x => by funext j; dsimp only [flipBit]; by_cases h : j = i <;> simp [h] }
    rw [show ∑ x : Fin k → Bool, g x = ∑ p : (Fin k → Bool) × R,
        boolSign (xor (P p.1 p.2) (boolInner p.1 z)) by
      dsimp only [g]; rw [Fintype.sum_prod_type]
      exact Equiv.sum_comp fl fun y => ∑ r : R, boolSign (xor (P y r) (boolInner y z))]
    simpa [Fintype.card_prod] using hcorr
  have hR_sum1 : ∀ (S : Finset (Fin ℓ)) (f : R → ℝ),
      ∑ rs : Finset (Fin ℓ) → R, f (rs S) * Fintype.card R =
        (∑ r : R, f r) * Fintype.card (Finset (Fin ℓ) → R) := by
    intro S f
    rw [← Finset.sum_mul]
    let eR : (Finset (Fin ℓ) → R) ≃ (R × ({T : Finset (Fin ℓ) // T ≠ S} → R)) :=
      { toFun := fun rs => (rs S, fun T => rs T.1)
        invFun := fun p T => if hT : T = S then p.1 else p.2 ⟨T, hT⟩
        left_inv := fun rs => by funext T; by_cases hT : T = S <;> simp [hT]
        right_inv := fun ⟨r, w⟩ => Prod.ext (by simp) (funext fun T => by simp [T.2]) }
    have hc := Fintype.card_congr eR; rw [Fintype.card_prod] at hc
    rw [← Equiv.sum_comp eR.symm, Fintype.sum_prod_type]
    have hsimp : ∀ r : R, ∑ w : {T : Finset (Fin ℓ) // T ≠ S} → R, f (eR.symm (r, w) S) =
        f r * Fintype.card ({T : Finset (Fin ℓ) // T ≠ S} → R) := fun r => by
      simp [eR, mul_comm]
    simp_rw [hsimp, ← Finset.sum_mul, hc, Nat.cast_mul]; ring
  have hR_card_pos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
  have hX_mean_eq : ∀ S : Finset (Fin ℓ), S ∈ ne →
      ∑ ω : Ω, X S ω = (∑ x : Fin k → Bool, g x) *
        (Fintype.card Ω / (Fintype.card (Fin k → Bool) * Fintype.card R)) := by
    intro S hS
    have hSne : S.Nonempty := (Finset.mem_filter.mp hS).2
    have hstep1 : ∑ ω : Ω, X S ω = ∑ v : Fin ℓ → Fin k → Bool,
        g (subsetXor v S) * (Fintype.card (Finset (Fin ℓ) → R) / Fintype.card R) := by
      dsimp only [Ω]; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hr := hR_sum1 S fun r => boolSign (xor (P (flipBit (subsetXor v S) i) r)
        (boolInner (flipBit (subsetXor v S) i) z))
      simp_rw [hX_eq]
      rw [← Finset.sum_mul] at hr
      have hdiv : (∑ rs : Finset (Fin ℓ) → R, boolSign (xor (P (flipBit (subsetXor v S) i) (rs S))
          (boolInner (flipBit (subsetXor v S) i) z))) =
          g (subsetXor v S) * Fintype.card (Finset (Fin ℓ) → R) / Fintype.card R :=
        eq_div_of_mul_eq hR_card_pos.ne' hr
      rw [hdiv, mul_div_assoc]
    rw [hstep1, ← Finset.sum_mul]
    have hV : ∑ v : Fin ℓ → Fin k → Bool, g (subsetXor v S) =
        ∑ y : Fin k → Bool, (eventCount (Fin ℓ → Fin k → Bool) (fun v => subsetXor v S = y) : ℝ) * g y := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := fun v => subsetXor v S)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2],
        Finset.sum_const, nsmul_eq_mul]
      congr 2; unfold eventCount; congr 1; ext v; simp
    have hK_pos : (0 : ℝ) < Fintype.card (Fin k → Bool) := Nat.cast_pos.mpr Fintype.card_pos
    rw [hV]
    have hV2 : ∑ y : Fin k → Bool, (eventCount (Fin ℓ → Fin k → Bool) (fun v => subsetXor v S = y) : ℝ) * g y =
        (∑ y : Fin k → Bool, g y) * (Fintype.card (Fin ℓ → Fin k → Bool) / Fintype.card (Fin k → Bool)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hu := congrArg (Nat.cast (R := ℝ)) (subsetXor_uniform hSne y)
      rw [Nat.cast_mul] at hu
      have hev : (eventCount (Fin ℓ → Fin k → Bool) (fun v => subsetXor v S = y) : ℝ) =
          Fintype.card (Fin ℓ → Fin k → Bool) / Fintype.card (Fin k → Bool) := eq_div_of_mul_eq hK_pos.ne' hu
      rw [hev]; ring
    rw [hV2, Fintype.card_prod, Nat.cast_mul]; ring
  have hmean : ∀ S ∈ ne, τ * Fintype.card Ω ≤ ∑ ω : Ω, X S ω := by
    intro S hS; rw [hX_mean_eq S hS]
    have hK_pos : (0 : ℝ) < Fintype.card (Fin k → Bool) := Nat.cast_pos.mpr Fintype.card_pos
    have hscale : 0 ≤ (Fintype.card Ω : ℝ) / (Fintype.card (Fin k → Bool) * Fintype.card R) := by positivity
    calc τ * Fintype.card Ω
        = (τ * (Fintype.card (Fin k → Bool) * Fintype.card R)) *
            (Fintype.card Ω / (Fintype.card (Fin k → Bool) * Fintype.card R)) := by
          field_simp [hK_pos.ne', hR_card_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hg_sum hscale
  have hpair : ∀ S ∈ ne, ∀ T ∈ ne, S ≠ T →
      (∑ ω : Ω, X S ω * X T ω) * Fintype.card Ω = (∑ ω : Ω, X S ω) * (∑ ω : Ω, X T ω) := by
    intro S hS T hT hST
    have hSne : S.Nonempty := (Finset.mem_filter.mp hS).2
    have hTne : T.Nonempty := (Finset.mem_filter.mp hT).2
    have hR2 : ∀ (f₁ f₂ : R → ℝ),
        (∑ rs : Finset (Fin ℓ) → R, f₁ (rs S) * f₂ (rs T)) * Fintype.card R ^ 2 =
          (∑ r : R, f₁ r) * (∑ r : R, f₂ r) * Fintype.card (Finset (Fin ℓ) → R) := by
      intro f₁ f₂
      let eR : (Finset (Fin ℓ) → R) ≃ (R × R × ({U : Finset (Fin ℓ) // U ≠ S ∧ U ≠ T} → R)) :=
        { toFun := fun rs => (rs S, rs T, fun U => rs U.1)
          invFun := fun ⟨r₁, r₂, w⟩ U => if U = S then r₁ else if U = T then r₂ else
            if hU : U ≠ S ∧ U ≠ T then w ⟨U, hU⟩ else r₁
          left_inv := fun rs => by
            funext U; by_cases h1 : U = S
            · simp [h1]
            · by_cases h2 : U = T
              · subst h2; simp [h1]
              · simp [h1, h2]
          right_inv := fun ⟨r₁, r₂, w⟩ => by
            refine Prod.ext (by simp) (Prod.ext (by simp [hST.symm]) (funext fun U => by simp [U.2.1, U.2.2])) }
      have hc := Fintype.card_congr eR; rw [Fintype.card_prod, Fintype.card_prod] at hc
      rw [← Equiv.sum_comp eR.symm, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hsimp : ∀ r₁ r₂ : R, ∑ _w : {U : Finset (Fin ℓ) // U ≠ S ∧ U ≠ T} → R,
          f₁ (eR.symm (r₁, r₂, _w) S) * f₂ (eR.symm (r₁, r₂, _w) T) =
          f₁ r₁ * f₂ r₂ * Fintype.card ({U : Finset (Fin ℓ) // U ≠ S ∧ U ≠ T} → R) := fun r₁ r₂ => by
        simp [eR, hST.symm, mul_comm]
      simp_rw [hsimp, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, hc, Nat.cast_mul]; ring
    have hstep1 : ∑ ω : Ω, X S ω * X T ω = ∑ v : Fin ℓ → Fin k → Bool,
        g (subsetXor v S) * g (subsetXor v T) * (Fintype.card (Finset (Fin ℓ) → R) / Fintype.card R ^ 2) := by
      dsimp only [Ω]; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp_rw [hX_eq]
      have hr := hR2
        (fun r => boolSign (xor (P (flipBit (subsetXor v S) i) r) (boolInner (flipBit (subsetXor v S) i) z)))
        (fun r => boolSign (xor (P (flipBit (subsetXor v T) i) r) (boolInner (flipBit (subsetXor v T) i) z)))
      rw [eq_div_of_mul_eq (pow_ne_zero 2 hR_card_pos.ne') hr]
      dsimp only [g]; ring
    rw [hstep1, ← Finset.sum_mul]
    have hV : ∑ v : Fin ℓ → Fin k → Bool, g (subsetXor v S) * g (subsetXor v T) =
        ∑ y : (Fin k → Bool) × (Fin k → Bool),
          (eventCount (Fin ℓ → Fin k → Bool) (fun v => subsetXor v S = y.1 ∧ subsetXor v T = y.2) : ℝ) *
            (g y.1 * g y.2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := fun v => (subsetXor v S, subsetXor v T))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_congr rfl (g := fun _ => g y.1 * g y.2) fun v hv => by
          have hp := (Finset.mem_filter.mp hv).2
          have h1 : subsetXor v S = y.1 := congrArg Prod.fst hp
          have h2 : subsetXor v T = y.2 := congrArg Prod.snd hp
          rw [h1, h2],
        Finset.sum_const, nsmul_eq_mul]
      congr 2; unfold eventCount; congr 1; ext v; simp [Prod.ext_iff]
    have hK_pos : (0 : ℝ) < Fintype.card (Fin k → Bool) := Nat.cast_pos.mpr Fintype.card_pos
    rw [hV]
    have hV2 : ∑ y : (Fin k → Bool) × (Fin k → Bool),
          (eventCount (Fin ℓ → Fin k → Bool) (fun v => subsetXor v S = y.1 ∧ subsetXor v T = y.2) : ℝ) *
            (g y.1 * g y.2) =
        (∑ x : Fin k → Bool, g x) ^ 2 * (Fintype.card (Fin ℓ → Fin k → Bool) / Fintype.card (Fin k → Bool) ^ 2) := by
      rw [Fintype.sum_prod_type, sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      have hu := congrArg (Nat.cast (R := ℝ)) (goldreich_levin_pairwise_indep hSne hTne hST y₁ y₂)
      rw [Nat.cast_mul, Nat.cast_pow] at hu
      have hev : (eventCount (Fin ℓ → Fin k → Bool) (fun v => subsetXor v S = y₁ ∧ subsetXor v T = y₂) : ℝ) =
          Fintype.card (Fin ℓ → Fin k → Bool) / Fintype.card (Fin k → Bool) ^ 2 :=
        eq_div_of_mul_eq (pow_ne_zero 2 hK_pos.ne') hu
      rw [hev]; ring
    rw [hV2, hX_mean_eq S hS, hX_mean_eq T hT, Fintype.card_prod, Nat.cast_mul]
    field_simp [hK_pos.ne', hR_card_pos.ne']
  have hcheb := pairwise_sign_chebyshev ne X τ hτ hmean (fun S _ ω => by rw [boolSign_sq]) hpair
  rw [hne_card] at hcheb
  have hsub : eventCount Ω (fun ω =>
      glPredictBit (fun S j => P (flipBit (subsetXor ω.1 S) j) (ω.2 S))
        (fun j => boolInner (ω.1 j) z) i ≠ z i) ≤
      eventCount Ω (fun ω => ∑ S ∈ ne, X S ω ≤ 0) := by
    classical
    unfold eventCount
    refine Finset.card_le_card fun ω hω => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    let v1 := ne.filter fun S =>
      xor (P (flipBit (subsetXor ω.1 S) i) (ω.2 S)) (S.fold xor false fun j => boolInner (ω.1 j) z) = true
    have hsum_v : ∑ S ∈ ne, boolSign (xor (P (flipBit (subsetXor ω.1 S) i) (ω.2 S))
        (S.fold xor false fun j => boolInner (ω.1 j) z)) = (ne.card : ℝ) - 2 * v1.card := by
      have hsplit : ∑ S ∈ ne, boolSign (xor (P (flipBit (subsetXor ω.1 S) i) (ω.2 S))
          (S.fold xor false fun j => boolInner (ω.1 j) z)) =
          ∑ S ∈ ne, ((1 : ℝ) - if xor (P (flipBit (subsetXor ω.1 S) i) (ω.2 S))
            (S.fold xor false fun j => boolInner (ω.1 j) z) = true then 2 else 0) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        cases xor (P (flipBit (subsetXor ω.1 S) i) (ω.2 S)) (S.fold xor false fun j => boolInner (ω.1 j) z) <;>
          norm_num [boolSign]
      rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
      dsimp only [v1]; ring
    have hX_sum : ∑ S ∈ ne, X S ω = boolSign (z i) * ((ne.card : ℝ) - 2 * v1.card) := by
      rw [← hsum_v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      dsimp only [X]; rw [boolSign_xor, mul_comm]
    rw [hX_sum]
    unfold glPredictBit at hω
    change decide (ne.card < 2 * v1.card) ≠ z i at hω
    cases hzi : z i with
    | true =>
      rw [hzi] at hω
      have hge : ¬ ne.card < 2 * v1.card := fun h => hω (decide_eq_true h)
      have : (2 * v1.card : ℝ) ≤ ne.card := by exact_mod_cast (not_lt.mp hge)
      norm_num [boolSign]; linarith
    | false =>
      rw [hzi] at hω
      have hlt : ne.card < 2 * v1.card := by
        by_contra h; exact hω (decide_eq_false h)
      have : (ne.card : ℝ) < 2 * v1.card := by exact_mod_cast hlt
      norm_num [boolSign]; linarith
  have hcast : (eventCount Ω (fun ω =>
      glPredictBit (fun S j => P (flipBit (subsetXor ω.1 S) j) (ω.2 S))
        (fun j => boolInner (ω.1 j) z) i ≠ z i) : ℝ) ≤
      eventCount Ω (fun ω => ∑ S ∈ ne, X S ω ≤ 0) := Nat.cast_le.mpr hsub
  exact (mul_le_mul_of_nonneg_right hcast (by positivity)).trans hcheb

/-- Single-batch Goldreich–Levin full-list recovery (§A.5): when `2^ℓ - 1 ≥ 8 k / τ²`,
the true vector `z` appears in `glCandidateList` (of size `2^ℓ`) with failure probability `≤ 1/8`. -/
theorem goldreich_levin_list_hit {ℓ k : Nat} {R : Type} [Fintype R] [Nonempty R]
    (P : (Fin k → Bool) → R → Bool) (z : Fin k → Bool) (τ : ℝ)
    (hτ : 0 < τ) (hcorr : τ * Fintype.card ((Fin k → Bool) × R) ≤
      ∑ p : (Fin k → Bool) × R, boolSign (xor (P p.1 p.2) (boolInner p.1 z)))
    (hM : 8 * (k : ℝ) ≤ τ ^ 2 * ((2 ^ ℓ - 1 : Nat) : ℝ)) :
    let Ω := (Fin ℓ → Fin k → Bool) × (Finset (Fin ℓ) → R)
    8 * eventCount Ω (fun ω =>
      ∀ b : Fin ℓ → Bool,
        glCandidateList (fun S j => P (flipBit (subsetXor ω.1 S) j) (ω.2 S)) b ≠ z) ≤
      Fintype.card Ω := by
  classical
  intro Ω
  let ansOf (ω : Ω) : Finset (Fin ℓ) → Fin k → Bool :=
    fun S j => P (flipBit (subsetXor ω.1 S) j) (ω.2 S)
  let badAll := Finset.univ.filter fun ω : Ω =>
    ∀ b : Fin ℓ → Bool, glCandidateList (ansOf ω) b ≠ z
  let badBit (i : Fin k) := Finset.univ.filter fun ω : Ω =>
    glPredictBit (ansOf ω) (fun j => boolInner (ω.1 j) z) i ≠ z i
  have hsub : badAll ⊆ Finset.univ.biUnion badBit := by
    intro ω hω
    have hall := (Finset.mem_filter.mp hω).2 (fun j => boolInner (ω.1 j) z)
    by_contra hnone
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, badBit, Finset.mem_filter, not_exists,
      Classical.not_not] at hnone
    exact hall (funext hnone)
  have hcard_le : (badAll.card : ℝ) ≤ ∑ i : Fin k, ((badBit i).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  by_cases hk0 : k = 0
  · subst hk0
    have hemp : badAll = ∅ := Finset.eq_empty_of_forall_notMem fun ω hω => by
      have := hsub hω; simp at this
    have hev : eventCount Ω (fun ω => ∀ b : Fin ℓ → Bool, glCandidateList (ansOf ω) b ≠ z) = 0 := by
      have : ∀ ω : Ω, ¬ ∀ b : Fin ℓ → Bool, glCandidateList (ansOf ω) b ≠ z := fun ω h =>
        absurd (show ω ∈ badAll from Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩) (by rw [hemp]; simp)
      simp [eventCount, this]
    rw [hev]; omega
  · have hMpos : (0 : ℝ) < τ ^ 2 * ((2 ^ ℓ - 1 : Nat) : ℝ) := by
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      linarith
    have hbit : ∀ i : Fin k, (badBit i).card ≤ (Fintype.card Ω : ℝ) / (τ ^ 2 * ((2 ^ ℓ - 1 : Nat) : ℝ)) := by
      intro i
      rw [le_div_iff₀ hMpos]
      have hb := goldreich_levin_bit_error (ℓ := ℓ) P z τ hτ hcorr i
      have heq : eventCount Ω (fun ω => glPredictBit (ansOf ω) (fun j => boolInner (ω.1 j) z) i ≠ z i) =
          (badBit i).card := by
        unfold eventCount; congr 1; ext ω; simp [badBit]
      rwa [← heq]
    have hsum : (badAll.card : ℝ) * (τ ^ 2 * ((2 ^ ℓ - 1 : Nat) : ℝ)) ≤ k * Fintype.card Ω := by
      calc (badAll.card : ℝ) * (τ ^ 2 * ((2 ^ ℓ - 1 : Nat) : ℝ))
          ≤ (∑ i : Fin k, ((badBit i).card : ℝ)) * (τ ^ 2 * ((2 ^ ℓ - 1 : Nat) : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_le hMpos.le
        _ ≤ (∑ _i : Fin k, (Fintype.card Ω : ℝ) / (τ ^ 2 * ((2 ^ ℓ - 1 : Nat) : ℝ))) *
              (τ ^ 2 * ((2 ^ ℓ - 1 : Nat) : ℝ)) :=
            mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => hbit i) hMpos.le
        _ = k * Fintype.card Ω := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc, div_mul_cancel₀ _ hMpos.ne']
    have h8 : 8 * (badAll.card : ℝ) ≤ Fintype.card Ω := by
      have h1 : (badAll.card : ℝ) * (8 * k) ≤ (badAll.card : ℝ) * (τ ^ 2 * ((2 ^ ℓ - 1 : Nat) : ℝ)) :=
        mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      nlinarith
    have hev : (eventCount Ω (fun ω => ∀ b : Fin ℓ → Bool, glCandidateList (ansOf ω) b ≠ z) : ℝ) = badAll.card := by
      unfold eventCount; congr 2; ext ω; simp [badAll]
    exact_mod_cast (hev.symm ▸ h8)

/-- Correlation averaging lemma (§A.5): if the expectation of a bounded function `f : C → ℝ`
with `f c ≤ 1` under a probability distribution `p` is at least `2 η`, then the `p`-mass of
contexts with `f c ≥ η` is at least `η`. -/
theorem correlation_averaging {C : Type} [Fintype C] (p f : C → ℝ) (η : ℝ)
    (hp : ∀ c, 0 ≤ p c) (hp1 : ∑ c : C, p c = 1) (hf1 : ∀ c, f c ≤ 1) (hη : 0 ≤ η)
    (havg : 2 * η ≤ ∑ c : C, p c * f c) :
    η ≤ ∑ c : C, if η ≤ f c then p c else 0 := by
  have hpt : ∀ c : C, p c * f c ≤ (if η ≤ f c then p c else 0) + η * p c := by
    intro c
    by_cases hc : η ≤ f c
    · rw [ite_eq_left hc]; nlinarith [hp c, hf1 c]
    · rw [ite_eq_right hc, zero_add]; nlinarith [hp c]
  have hsum : ∑ c : C, p c * f c ≤ (∑ c : C, if η ≤ f c then p c else 0) + η := by
    calc ∑ c : C, p c * f c
        ≤ ∑ c : C, ((if η ≤ f c then p c else 0) + η * p c) := Finset.sum_le_sum fun c _ => hpt c
      _ = (∑ c : C, if η ≤ f c then p c else 0) + η * ∑ c : C, p c := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ c : C, if η ≤ f c then p c else 0) + η := by rw [hp1, mul_one]
  linarith

end GoldreichLevin

end NPOracle.WeakList