import Theoretical.Inverse.Clocks.ClockOrder

/-! # Ordered eigenvalue bounds for the neutral clock -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Ordered
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d p q : ℕ} {x y a b c γ : ℝ} {A R H Y Z : Square d}

theorem clock_bounds (hq : 0 < q) (hp : q ≤ p)
    (hr : 0 ≤ R) (hr' : R ≤ 1) (hh : 0 ≤ H) (hh' : H ≤ 1)
    (hy : (reading p q R H).IsHermitian) (hf : (nextReading p q R H).IsHermitian)
    (i : Fin d) :
    let r := values hr.posSemidef.isHermitian i
    let b := stepSize p
    let a := 1-b
    a*r^q ≤ values hy i ∧ values hy i ≤ a*r^q + b*r^p ∧
      a*r^q - (2*b)*r^p ≤ values hf i ∧ values hf i ≤ a*r^q - b*r^p := by
  have hs := hr.posSemidef.isHermitian
  obtain ⟨h₁,h₂,h₃,h₄⟩ := clock_profiles hq hp hr hr'
  obtain ⟨g₁,g₂,g₃,g₄⟩ := clock_bracket hq hp hr hr' hh hh'
  refine ⟨sorted_le (U := hs.eigenvectorUnitary) (V := hy.eigenvectorUnitary)
    h₁ (values_mono hy) ?_ i, sorted_le (U := hy.eigenvectorUnitary) (V := hs.eigenvectorUnitary)
    (values_mono hy) h₂ ?_ i, sorted_le (U := hs.eigenvectorUnitary) (V := hf.eigenvectorUnitary)
    h₃ (values_mono hf) ?_ i, sorted_le (U := hf.eigenvectorUnitary) (V := hs.eigenvectorUnitary)
    (values_mono hf) h₄ ?_ i⟩
  · rwa [form_real,form_pow,← represent hs,← represent hy]
  · rwa [form_add,form_real,form_real,form_pow,form_pow,← represent hs,← represent hy]
  · rwa [form_sub,form_real,form_real,form_pow,form_pow,← represent hs,← represent hf]
  · rwa [form_sub,form_real,form_real,form_pow,form_pow,← represent hs,← represent hf]

theorem ordered_estimates (hq : 0 < q) (hp : q ≤ p)
    (hr : 0 ≤ R) (hr' : R ≤ 1) (hh : 0 ≤ H) (hh' : H ≤ 1) :
    0 ≤ nextReading p q R H ∧ nextReading p q R H ≤ reading p q R H ∧
      reading p q R H ≤ 1 ∧
    ∀ (hy : (reading p q R H).IsHermitian) (hf : (nextReading p q R H).IsHermitian)
      (i : Fin d), let y := values hy i
                   let f := values hf i
                   y - scale p q * y ^ ((p:ℝ)/q) ≤ f ∧
                   f ≤ y - stepSize p * y ^ ((p:ℝ)/q) := by
  obtain ⟨he₁,he₂,he₃⟩ := clock_positive hq hp hr hr' hh hh'
  refine ⟨he₁,he₂,he₃,?_⟩
  intro hy hf i
  let b := stepSize p
  have hb : 0 < b := (clock_constants hq hp).1
  have hu : b ≤ 1/32 := (clock_constants hq hp).2.1
  let r := values hr.posSemidef.isHermitian i
  obtain ⟨h₁,h₂,h₃,h₄⟩ := clock_bounds hq hp hr hr' hh hh' hy hf i
  obtain ⟨hr₀,hr₁⟩ := value_window hr hr' i
  have htop : values hy i ≤ r^q := by
    have hc : b*r^p ≤ b*r^q :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr₀ hr₁ hp) hb.le
    exact h₂.trans (by dsimp [r,b] at hc ⊢; linarith)
  obtain ⟨ha,hb'⟩ := power_ratio hq (by linarith : 0 < 1-b) hr₀ h₁ htop p
  dsimp only [scale]
  constructor
  · linarith only [h₂,h₃,mul_le_mul_of_nonneg_left hb' hb.le]
  · linarith only [h₁,h₄,mul_le_mul_of_nonneg_left ha hb.le]

end BoundaryDomains.Clock
