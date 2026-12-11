import MathlibImports

namespace NuSeal

/-- Scalar loss accounting over reals, allowing quantum-induced probabilities. -/
theorem hybrid_loss_positive_part (eps delta d₁ d₂ nu p₀ p₁ p₂ success : ℝ)
    (h0 : eps * (1 - delta) ≤ p₀)
    (h01 : |p₀ - p₁| ≤ d₁) (h12 : |p₁ - p₂| ≤ d₂)
    (hext : p₂ - nu ≤ success) (hs : 0 ≤ success) :
    max 0 (eps * (1 - delta) - d₁ - d₂ - nu) ≤ success := by
  apply max_le hs
  have h01' := (abs_le.mp h01).2
  have h12' := (abs_le.mp h12).2
  linarith

/-- A mean advantage forces positive mass of good keys. -/
theorem good_key_mass (beta mass : ℝ)
    (hb : 0 < beta) (hbhalf : beta ≤ 1 / 2)
    (hmean : beta ≤ mass / 2 + (1 - mass) * beta / 2) :
    beta / (1 - beta) ≤ mass ∧ beta ≤ mass := by
  have hden : 0 < 1 - beta := by linarith
  have hprod : beta ≤ mass * (1 - beta) := by nlinarith
  have hfrac : beta / (1 - beta) ≤ mass := (div_le_iff₀ hden).mpr hprod
  have hbase : beta ≤ beta / (1 - beta) := by
    apply (le_div_iff₀ hden).mpr
    nlinarith
  exact ⟨hfrac, le_trans hbase hfrac⟩

/-- The two baseline estimates stay separated after both explicit error charges. -/
theorem baseline_estimator_separation (zeta betaKE error : ℝ)
    (hz : 0 < zeta) (hb : betaKE ≤ zeta / 16) (he : error ≤ zeta / 8) :
    2 * betaKE + 2 * error ≤ 3 * zeta / 8 ∧
    3 * zeta / 8 < 5 * zeta / 8 ∧
    5 * zeta / 8 ≤ zeta - 2 * betaKE - 2 * error := by
  constructor
  · linarith
  constructor <;> linarith

end NuSeal
