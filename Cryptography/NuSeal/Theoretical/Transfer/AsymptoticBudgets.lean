import Theoretical.Encryption.WrapperResources
import Theoretical.Transfer.Negligible

/-! # Eventual primitive-loss thresholds at fixed inverse polynomials

These are arithmetic consequences of negligible primitive envelopes and
proved polynomial public sizes. They do not supply security, uniform-context
admissibility, or a machine-time certificate by probability algebra.
-/
namespace NuSeal.AsymptoticBudgets
open WrapperResources

theorem negligible_mul_polynomiallyBounded {f : Nat → ℝ} {cost : Nat → Nat}
    (hf : Negligible f) (hc : PolynomiallyBounded cost) :
    Negligible (fun n => (cost n : ℝ)*f n) := by
  obtain ⟨p, hp⟩ := hc
  apply negligible_of_eventually_abs_le (negligible_mul_polynomial hf p.coefficient p.degree) 0
  intro n _
  simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (cost n) : (0 : ℝ) ≤ cost n),
    abs_of_nonneg (Nat.cast_nonneg p.coefficient : (0 : ℝ) ≤ p.coefficient),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ)+1)^p.degree)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact_mod_cast hp n

/-- A fixed polynomial can multiply a negligible gap before taking an
arbitrary fixed constant threshold. No probability independence is needed. -/
theorem eventually_scaled_le_one {f : Nat → ℝ} {scale : Nat → Nat}
    (hf : Negligible f) (hs : PolynomiallyBounded scale) :
    ∃ N, ∀ n, N ≤ n → (scale n : ℝ)*|f n| ≤ 1 := by
  obtain ⟨N, hN⟩ := negligible_mul_polynomiallyBounded hf hs 0
  refine ⟨N, ?_⟩
  intro n hn
  simpa only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (scale n) : (0 : ℝ) ≤ scale n), pow_zero, div_one] using hN n hn

/-- Eventual quantitative smallness against an explicit inverse polynomial. -/
theorem eventually_le_inverse {f : Nat → ℝ} (hf : Negligible f) (C d : Nat) (hC : 0 < C) :
    ∃ N, ∀ n, N ≤ n → f n ≤ 1 / ((C : ℝ)*((n : ℝ)+1)^d) := by
  have hs : PolynomiallyBounded (fun n => C*(n+1)^d) := ⟨⟨C,d⟩, fun _ => le_rfl⟩
  obtain ⟨N,hN⟩ := eventually_scaled_le_one hf hs
  refine ⟨N, ?_⟩
  intro n hn
  have h := hN n hn
  have hc : (0 : ℝ) < C := by exact_mod_cast hC
  have hd : (0 : ℝ) < (C : ℝ)*((n : ℝ)+1)^d := by positivity
  have hm : ((C : ℝ)*((n : ℝ)+1)^d)*|f n| ≤ 1 := by exact_mod_cast h
  exact le_trans (le_abs_self _) ((le_div_iff₀ hd).mpr (by nlinarith))

/-- Polynomial-weighted sender/receiver terms and the one GC iO term are
negligible under their original primitive envelopes. -/
theorem endpointLoss_negligible
    (lw known imageTape : Nat → Nat) (hs : PolynomiallyBounded lw)
    (hk : PolynomiallyBounded known) (hr : PolynomiallyBounded imageTape)
    (sender receiver gcIO : Nat → ℝ) (hSender : Negligible sender)
    (hReceiver : Negligible receiver) (hGC : Negligible gcIO) :
    Negligible (fun n => KE.endpointLoss (lw n) (known n) (imageTape n)
      (sender n) (receiver n) (gcIO n)) := by
  have hlabel := polynomiallyBounded_add (polynomiallyBounded_const 1) hr
  have hfirst := negligible_mul_polynomiallyBounded hSender (polynomiallyBounded_mul hs hlabel)
  have hsecond := negligible_mul_polynomiallyBounded hReceiver (polynomiallyBounded_add hs hk)
  have h := negligible_add (negligible_add hfirst hsecond) hGC
  simpa only [KE.endpointLoss, KE.labelBits, Nat.cast_mul] using h

theorem migrationLoss_negligible
    (lw : Nat → Nat) (hlw : PolynomiallyBounded lw)
    (receiver sourceIO : Nat → ℝ) (hR : Negligible receiver) (hIO : Negligible sourceIO) :
    Negligible (fun n => (lw n : ℝ)*receiver n + sourceIO n) :=
  negligible_add (negligible_mul_polynomiallyBounded hR hlw) hIO

/-- Original zeta/16 threshold, including the actual nextpow2 payload menu. -/
theorem eventually_endpoint_small
    {beta : Nat → ℝ} (hbeta : Negligible beta)
    (payload : Nat → Nat) (hp : PolynomiallyBounded payload)
    (Ca da : Nat) (hCa : 0 < Ca) :
    ∃ N, ∀ n, N ≤ n → beta n ≤
      (orientedThreshold (inverseThreshold Ca da n) (payload n) : ℝ)/16 := by
  have hJ : PolynomiallyBounded (fun n => nextPowerOfTwo (payload n)) :=
    polynomiallyBounded_of_le
      (polynomiallyBounded_mul (polynomiallyBounded_const 2)
        (polynomiallyBounded_add hp (polynomiallyBounded_const 1)))
      (fun n => nextPowerOfTwo_le_twice_add_one (payload n))
  have hden : PolynomiallyBounded (fun n => 8*(Ca*(n+1)^da)*nextPowerOfTwo (payload n)) := by
    exact polynomiallyBounded_mul
      (polynomiallyBounded_mul (polynomiallyBounded_const 8) ⟨⟨Ca,da⟩, fun _ => le_rfl⟩) hJ
  obtain ⟨N,hN⟩ := eventually_scaled_le_one hbeta hden
  refine ⟨N, ?_⟩
  intro n hn
  have hc : (0 : ℝ) < Ca := by exact_mod_cast hCa
  have hj : (0 : ℝ) < nextPowerOfTwo (payload n) := by exact_mod_cast nextPowerOfTwo_pos (payload n)
  have hnpos : (0 : ℝ) < (n : ℝ)+1 := by positivity
  have he : (orientedThreshold (inverseThreshold Ca da n) (payload n) : ℝ)/16 =
      1 / (8*((Ca : ℝ)*((n : ℝ)+1)^da)*(nextPowerOfTwo (payload n) : ℝ)) := by
    unfold orientedThreshold inverseThreshold
    push_cast
    field_simp
    ring
  rw [he]
  have hb := hN n hn
  have hb' : (8*((Ca : ℝ)*((n : ℝ)+1)^da)*(nextPowerOfTwo (payload n) : ℝ))*|beta n| ≤ 1 := by
    exact_mod_cast hb
  apply le_trans (le_abs_self _)
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith

/-- The other original finite threshold is epsilon0/4, not a new asymptotic
loss formula with an extra factor Q_E. -/
theorem eventually_migration_small
    {loss : Nat → ℝ} (hloss : Negligible loss) (Ce de : Nat) (hCe : 0 < Ce) :
    ∃ N, ∀ n, N ≤ n → loss n ≤ (inverseThreshold Ce de n : ℝ)/4 := by
  obtain ⟨N,hN⟩ := eventually_le_inverse hloss (4*Ce) de (by positivity)
  refine ⟨N, ?_⟩
  intro n hn
  convert hN n hn using 1
  unfold inverseThreshold
  push_cast
  ring

/-- Support separation's image-role condition is a separate eventual bound. -/
theorem eventually_image_sender_lt_one {rho : Nat → ℝ} (hr : Negligible rho) :
    ∃ N, ∀ n, N ≤ n → rho n < 1 := by
  obtain ⟨N,hN⟩ := hr 1
  refine ⟨max N 1, ?_⟩
  intro n hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have h := hN n ((le_max_left _ _).trans hn)
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hi : 1 / ((n : ℝ)+1) < 1 := by
    apply (div_lt_one (by positivity)).mpr
    linarith
  simp only [pow_one] at h
  exact lt_of_le_of_lt ((le_abs_self _).trans h) hi

/-- The three finite cryptographic thresholds hold simultaneously at every
sufficiently large original index. Image support separation remains distinct
from the outer extraction loss and source migration loss. -/
theorem eventual_original_budgets
    (lw known imageTape payload : Nat → Nat)
    (hlw : PolynomiallyBounded lw) (hk : PolynomiallyBounded known)
    (hr : PolynomiallyBounded imageTape) (hp : PolynomiallyBounded payload)
    (outerSender outerReceiver imageSender imageReceiver gcIO sourceIO : Nat → ℝ)
    (hOS : Negligible outerSender) (hOR : Negligible outerReceiver)
    (hIS : Negligible imageSender) (hIR : Negligible imageReceiver)
    (hGC : Negligible gcIO) (hSrc : Negligible sourceIO)
    (Ca da Ce de : Nat) (hCa : 0 < Ca) (hCe : 0 < Ce) :
    ∃ N0, ∀ n, N0 ≤ n →
      imageSender n < 1 ∧
      KE.endpointLoss (lw n) (known n) (imageTape n)
        (outerSender n) (imageReceiver n) (gcIO n) ≤
          (orientedThreshold (inverseThreshold Ca da n) (payload n) : ℝ)/16 ∧
      (lw n : ℝ)*outerReceiver n + sourceIO n ≤ (inverseThreshold Ce de n : ℝ)/4 := by
  obtain ⟨Ni,hi⟩ := eventually_image_sender_lt_one hIS
  obtain ⟨Nb,hb⟩ := eventually_endpoint_small
    (endpointLoss_negligible lw known imageTape hlw hk hr outerSender imageReceiver gcIO hOS hIR hGC)
    payload hp Ca da hCa
  obtain ⟨Ns,hs⟩ := eventually_migration_small
    (migrationLoss_negligible lw hlw outerReceiver sourceIO hOR hSrc) Ce de hCe
  refine ⟨max Ni (max Nb Ns), ?_⟩
  intro n hn
  exact ⟨hi n ((le_max_left _ _).trans hn),
    hb n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)),
    hs n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))⟩

end NuSeal.AsymptoticBudgets
