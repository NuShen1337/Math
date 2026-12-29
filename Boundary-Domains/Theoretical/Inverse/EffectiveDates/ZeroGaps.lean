import Theoretical.Inverse.EffectiveDates.PaymentDifference

/-! # Strict positivity of the weights detects every positive gap -/

namespace BoundaryDomains.Effective

open Controller

variable {U : Graph} {m : ℕ} {ρ : ℚ} {T : ℕ → ℕ} {L : ℕ → Graph}

theorem zero_payments (hs : OneSeries U.G m ρ T L) {f : Graph → ℝ}
    (hf : ∀ X, 0 ≤ f X ∧ f X ≤ X.n)
    (he : f U = ∑' i, paymentWeight ρ T L i * f (L i)) :
    f U = 0 ↔ ∀ i, f (L i) = 0 := by
  rw [he]
  constructor
  · intro h i
    have hp (j : ℕ) : 0 ≤ paymentWeight ρ T L j * f (L j) :=
      mul_nonneg (weighted_pos hs j).le (hf _).1
    have hi := (summable_payments hs hf).le_tsum i (fun j _ => hp j)
    have hz := le_antisymm (hi.trans_eq h) (hp i)
    exact (mul_eq_zero.mp hz).resolve_left (weighted_pos hs i).ne'
  intro h
  simp only [h,mul_zero,tsum_zero]

theorem weighted_u_zero (hs : OneSeries U.G m ρ T L) :
    U.u = 0 ↔ ∀ i, (L i).u = 0 := by
  apply zero_payments hs (f:=Graph.u) _ (weighted_u hs)
  intro G
  exact ⟨sub_nonneg.mpr (strict_le_complex _ _),
    (sub_le_self _ (rational_range G).1).trans (strict_range G).2⟩

theorem weighted_v_zero (hs : OneSeries U.G m ρ T L) :
    U.v = 0 ↔ ∀ i, (L i).v = 0 := by
  apply zero_payments hs (f:=Graph.v) _ (weighted_v hs)
  intro G
  exact ⟨sub_nonneg.mpr (strict_le_soft _ _),
    (sub_le_self _ (strict_range G).1).trans (soft_range G).2⟩

end BoundaryDomains.Effective
