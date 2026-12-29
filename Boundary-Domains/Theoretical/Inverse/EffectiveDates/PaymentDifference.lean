import Statement.Foundations.RefineCuts.RationalAxis
import Statement.Inverse.SeriesGraph.OneSeries
import Theoretical.Inverse.SeriesDegrees.OneSeriesTotal

/-! # Subtracting two absolutely convergent payment series -/

namespace BoundaryDomains.Effective

open Controller

variable {U : Graph} {m : ℕ} {ρ : ℚ} {T : ℕ → ℕ} {L : ℕ → Graph}

theorem rational_range (G : Graph) :
    0 ≤ strictRead .rational G ∧ strictRead .rational G ≤ G.n := by
  refine ⟨?_,(strict_le_complex _ _).trans (strict_range G).2⟩
  obtain ⟨P,hp,_⟩ := optimum_attained .rational G.G.Adj 1 (le_refl (0:ℝ))
  exact (score_nonneg P).trans (hp.le_envelope Nat.one_pos)

theorem payment_difference (hs : OneSeries U.G m ρ T L)
    {f g : Graph → ℝ} (hf : ∀ X, 0 ≤ f X ∧ f X ≤ X.n)
    (hg : ∀ X, 0 ≤ g X ∧ g X ≤ X.n) :
    onSeries m ρ T L f - onSeries m ρ T L g =
      ∑' i, paymentWeight ρ T L i * (f (L i) - g (L i)) := by
  have h := (summable_payments hs hf).tsum_sub (summable_payments hs hg)
  rw [onSeries,onSeries,add_sub_add_left_eq_sub,← h]
  simp only [mul_sub]

theorem weighted_u (hs : OneSeries U.G m ρ T L) :
    U.u = ∑' i, paymentWeight ρ T L i * (L i).u := by
  change strict .complex U.G.Adj - strict .rational U.G.Adj = _
  rw [hs.exactValue.analytic,hs.exactValue.arithmetic]
  exact payment_difference hs strict_range rational_range

theorem weighted_v (hs : OneSeries U.G m ρ T L) :
    U.v = ∑' i, paymentWeight ρ T L i * (L i).v := by
  change soft .complex U.G.Adj - strict .complex U.G.Adj = _
  rw [hs.exactValue.limiting,hs.exactValue.analytic]
  exact payment_difference hs soft_range strict_range

end BoundaryDomains.Effective
