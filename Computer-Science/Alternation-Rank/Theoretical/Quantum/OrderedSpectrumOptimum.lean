import Theoretical.Quantum.FourierParityOperator
import Theoretical.Quantum.GramParityScore
import Theoretical.Quantum.OneQueryAsymptotic
import Theoretical.Quantum.OneQuerySpectrum
import Theoretical.Quantum.OrderedBitGramSDP
import Theoretical.Quantum.OrderedEven
import Theoretical.Quantum.OrderedGramOptimum
import Theoretical.Quantum.OrderedSpectrumOptimumModel
import Theoretical.Quantum.TwistedReadout

open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace NPOracle.PhaseGram

open OrderedGramSDP OrderedAdversary

private theorem conjugated_effect {I : Type} [Fintype I] [DecidableEq I]
    {E U : Matrix I I ℂ} (hE : IsBinaryEffect E) (hU : Uᴴ * U = 1) :
    IsBinaryEffect (Uᴴ * E * U) := by
  refine ⟨hE.1.conjTranspose_mul_mul_same _, ?_⟩
  have h := hE.2.conjTranspose_mul_mul_same U
  simpa only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, hU] using h

private theorem trace_change_of_basis {I : Type} [Fintype I] [DecidableEq I]
    (E A U : Matrix I I ℂ) (hU : U * Uᴴ = 1) :
    Matrix.trace ((Uᴴ * E * U) * (Uᴴ * A * U)) = Matrix.trace (E * A) := by
  calc
    _ = Matrix.trace (Uᴴ * E * (U * Uᴴ) * A * U) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Uᴴ * (E * A * U)) := by simp only [hU, Matrix.mul_one, Matrix.mul_assoc]
    _ = Matrix.trace ((E * A * U) * Uᴴ) := Matrix.trace_mul_comm _ _
    _ = _ := by rw [Matrix.mul_assoc (E * A), hU, Matrix.mul_one]

private theorem effect_optimum_conjugate {I : Type} [Fintype I] [DecidableEq I]
    {A D U : Matrix I I ℂ} {score : ℝ} (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1)
    (hD : Uᴴ * A * U = D)
    (hbest : ∃ E, IsBinaryEffect E ∧ (Matrix.trace (E * D)).re = score)
    (hmax : ∀ E, IsBinaryEffect E → (Matrix.trace (E * D)).re ≤ score) :
    (∃ E, IsBinaryEffect E ∧ (Matrix.trace (E * A)).re = score) ∧
    (∀ E, IsBinaryEffect E → (Matrix.trace (E * A)).re ≤ score) := by
  constructor
  · obtain ⟨E, hE, hscore⟩ := hbest
    have hA : (Uᴴ)ᴴ * D * Uᴴ = A := by
      rw [Matrix.conjTranspose_conjTranspose, ← hD]
      calc
        _ = (U * Uᴴ) * A * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = A := by rw [hU', Matrix.one_mul, Matrix.mul_one]
    have hU'' : (Uᴴ)ᴴ * Uᴴ = 1 := by simpa only [Matrix.conjTranspose_conjTranspose] using hU'
    have htrace := trace_change_of_basis E D (Uᴴ) (by
      simpa only [Matrix.conjTranspose_conjTranspose] using hU)
    rw [hA] at htrace
    exact ⟨_, conjugated_effect hE hU'', (congrArg Complex.re htrace).trans hscore⟩
  · intro E hE
    have htrace := trace_change_of_basis E A U hU'
    rw [hD] at htrace
    exact (congrArg Complex.re htrace).symm.le.trans (hmax _ (conjugated_effect hE hU))

private theorem pure_gram_psd {a m : Nat} {G : RankMatrix a} (hG : PureBatchGram m G) :
    G.PosSemidef := by
  obtain ⟨B, finite, cuts, ψ, _, _, h⟩ := hG
  let _ : Fintype B := finite
  let v (i : Fin (a + 1)) := phaseState (fun b => batchPhaseWord (cuts b) i) ψ
  have he : G = Matrix.gram ℂ v := by ext i j; exact (h i j).symm
  exact he ▸ Matrix.posSemidef_gram ℂ v

private theorem pure_gram_diag {a m : Nat} {G : RankMatrix a} (hG : PureBatchGram m G) :
    ∀ i, G i i = 1 := by
  obtain ⟨weight, _, hmass, rfl⟩ := (pure_batch_gram_iff G).mp hG
  intro i
  have hprod (w : LegalWord a m) : wordProduct w.val i i = 1 := by
    cases h : w.val i <;> norm_num [wordProduct, sign, h]
  simp [convexGram, hprod, hmass]

private theorem uniform_readout_optimum {a m : Nat} (hodd : a % 2 = 1)
    {G : RankMatrix a} (hG : PureBatchGram m G) (hInv : twistedConjugate m G = G) :
    let best := spectrumParityScore (fun j => (fourierEntry m j j G).re)
    (∃ P Q : RankMatrix a, P.PosSemidef ∧ Q.PosSemidef ∧ P + Q = G ∧
      uniformParityScore P Q = best) ∧
    (∀ P Q : RankMatrix a, P.PosSemidef → Q.PosSemidef → P + Q = G →
      uniformParityScore P Q ≤ best) := by
  dsimp only
  let spectrum (j : Fin (a + 1)) := (fourierEntry m j j G).re
  let A := CFC.sqrt G * paritySignMatrix a * CFC.sqrt G
  have heven : (a + 1) % 2 = 0 := by omega
  have hpsd := pure_gram_psd hG
  obtain ⟨U, hU, hU', hD⟩ := fourier_half_operator_conjugate m heven G hpsd hInv
  change Uᴴ * A * U = halfFrequencyOperator spectrum at hD
  obtain ⟨hbest, hmax⟩ := half_frequency_effect_optimum heven spectrum
  obtain ⟨⟨E, hE, he⟩, hu⟩ := effect_optimum_conjugate hU hU' hD hbest hmax
  have hdiv (s : ℝ) : (1 / 2 : ℝ) + ((1 / 2 : ℝ) * s) / (a + 1 : ℝ) =
      1 / 2 + s / (2 * (a + 1 : ℝ)) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  constructor
  · obtain ⟨P, Q, hp, hq, hs, hv⟩ := uniform_parity_gram_of_effect hodd (pure_gram_diag hG) hpsd hE
    refine ⟨P, Q, hp, hq, hs, ?_⟩
    change uniformParityScore P Q = spectrumParityScore spectrum
    rw [hv, show (Matrix.trace (E * A)).re = _ from he]
    exact hdiv _
  · intro P Q hp hq hs
    obtain ⟨F, hF, hf⟩ := uniform_parity_score_effect hodd (pure_gram_diag hG) hp hq hs
    rw [hf]
    change (1 / 2 : ℝ) + (Matrix.trace (F * A)).re / (a + 1 : ℝ) ≤ spectrumParityScore spectrum
    rw [spectrumParityScore, ← hdiv]
    have hL : 0 ≤ (a + 1 : ℝ) := by positivity
    exact add_le_add_right (div_le_div_of_nonneg_right (hu F hF) hL) _

/-- The symmetric spectra and the actual one-batch worst-case scores have the same upper envelope. -/
theorem even_phase_achieves_iff_spectrum {a m : Nat} {p : ℝ} (hodd : a % 2 = 1) :
    PhaseAchieves a (fun _ => m) 1 p ↔
      ∃ w : LegalWord a m → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1 ∧
        p ≤ spectrumParityScore (mixedSpectrum w) := by
  constructor
  · intro hp
    obtain ⟨G, hG, P, hP, hs, hscore⟩ := single_batch_readout_of_phase_achieves hp
    obtain ⟨havg, Q, hQ, hsum, hdiag⟩ := twisted_gram_uniform_readout hG hodd P hP hs
    let H : RankMatrix a := Matrix.of (twistedAverage m G)
    let spectrum (j : Fin (a + 1)) := (fourierEntry m j j H).re
    have hinv : twistedConjugate m H = H := twisted_average_invariant m G
    obtain ⟨w, hw, hmass, he⟩ :=
      (twisted_spectrum_convex m spectrum).mp ⟨H, havg, hinv, fun _ => rfl⟩
    have hmean : p ≤ uniformParityScore (Q false) (Q true) := by
      have hmean' : p ≤ (∑ j, (P (parityLabel j) j j).re) / (a + 1 : ℝ) := by
        apply (le_div_iff₀ (by positivity)).mpr
        calc
          _ = ∑ _ : Fin (a + 1), p := by simp [mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun j _ => hscore j
      unfold uniformParityScore
      apply (le_div_iff₀ (by positivity)).mpr
      calc
        _ = ∑ _ : Fin (a + 1), p := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun j _ => by
          have hj := hdiag j
          cases h : parityLabel j <;> simp only [h, Bool.false_eq_true, ite_false, ite_true] at hj ⊢ <;>
            exact hj ▸ hmean'
    have ho := (uniform_readout_optimum hodd (G := H) havg hinv).2 _ _ (hQ false) (hQ true) hsum
    have heq : mixedSpectrum w = spectrum := funext he
    exact ⟨w, hw, hmass, heq ▸ hmean.trans ho⟩
  · rintro ⟨w, hw, hmass, hp⟩
    obtain ⟨G, hG, hinv, hdiag⟩ := (twisted_spectrum_convex m (mixedSpectrum w)).mpr
      ⟨w, hw, hmass, fun _ => rfl⟩
    let H : RankMatrix a := Matrix.of G
    obtain ⟨P, Q, hp', hq', hs, hscore⟩ := (uniform_readout_optimum hodd (G := H) hG hinv).1
    let both (b : Bool) := if b then Q else P
    have hboth : ∀ c, (both c).PosSemidef := by intro c; cases c <;> simp [both, hp', hq']
    have hs' : both false + both true = H := hs
    obtain ⟨havg, R, hR, hsum, hvalues⟩ := twisted_gram_uniform_readout (G := H) hG hodd both hboth hs'
    apply phase_achieves_of_single_gram havg R hR hsum p
    intro i
    rw [hvalues i]
    have hsum' : (∑ j, (both (parityLabel j) j j).re) / (a + 1 : ℝ) = uniformParityScore P Q := by
      unfold uniformParityScore
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      cases parityLabel j <;> simp [both]
    rw [hsum', hscore]
    exact (funext hdiag).symm ▸ hp

theorem retainedRank_length {a : Nat} (ha : 0 < a) :
    retainedRank a + 1 = 2 * ((a + 1) / 2) := by
  unfold retainedRank
  split <;> omega

private theorem retainedRank_odd {a : Nat} (ha : 0 < a) : retainedRank a % 2 = 1 := by
  unfold retainedRank
  split <;> omega

private theorem even_phase_cycle_iff {a m : Nat} {p : ℝ} (hodd : a % 2 = 1) :
    PhaseAchieves a (fun _ => m) 1 p ↔ PhaseAchieves (a + 1) (fun _ => m) 1 p := by
  constructor
  · rintro ⟨B, finite, P, out, hp⟩
    let _ : Fintype B := finite
    obtain ⟨Q, hQ⟩ :=
      (phase_plan_even_success_iff (width := fun _ => m) hodd 1 out p).mp ⟨P, hp⟩
    exact ⟨B, finite, Q, out, hQ⟩
  · rintro ⟨B, finite, Q, out, hq⟩
    let _ : Fintype B := finite
    obtain ⟨P, hP⟩ :=
      (phase_plan_even_success_iff (width := fun _ => m) hodd 1 out p).mpr ⟨Q, hq⟩
    exact ⟨B, finite, P, out, hP⟩

private theorem phase_retained_cycle_iff {a m : Nat} {p : ℝ} (ha : 0 < a) :
    PhaseAchieves a (fun _ => m) 1 p ↔ PhaseAchieves (retainedRank a) (fun _ => m) 1 p := by
  by_cases h : a % 2 = 0
  · have heq : a - 1 + 1 = a := by omega
    have hodd : (a - 1) % 2 = 1 := by omega
    simpa only [retainedRank, ite_eq_left h, heq] using (even_phase_cycle_iff (m := m) (p := p) hodd).symm
  · simp [retainedRank, h]

/-- A single bit-query batch attains a bound exactly when some legal spectrum attains it. -/
theorem linear_bit_achieves_iff_spectrum {a m : Nat} {p : ℝ} (ha : 0 < a) :
    LinearBitAchieves a (fun _ => m) 1 p ↔
      ∃ w : LegalWord (retainedRank a) m → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1 ∧
        p ≤ spectrumParityScore (mixedSpectrum w) :=
  phase_achieves_iff_linear_bit.symm.trans
    ((phase_retained_cycle_iff ha).trans (even_phase_achieves_iff_spectrum (retainedRank_odd ha)))

/-- The maximum over the legal spectra is attained and equals the optimal worst-case score. -/
theorem linear_bit_spectrum_attains {a m : Nat} (ha : 0 < a) :
    ∃ w : LegalWord (retainedRank a) m → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1 ∧
      (∀ v : LegalWord (retainedRank a) m → ℝ, (∀ u, 0 ≤ v u) → (∑ u, v u) = 1 →
        spectrumParityScore (mixedSpectrum v) ≤ spectrumParityScore (mixedSpectrum w)) ∧
      ∀ p, LinearBitAchieves a (fun _ => m) 1 p ↔ p ≤ spectrumParityScore (mixedSpectrum w) := by
  obtain ⟨best, hbest, hOpt⟩ := gram_sdp_attains (a := a) (width := fun _ => m) (r := 1)
  have spectral_bound (v : LegalWord (retainedRank a) m → ℝ) (hv : ∀ u, 0 ≤ v u)
      (hmass : (∑ u, v u) = 1) : spectrumParityScore (mixedSpectrum v) ≤ best := by
    apply (hOpt _).mp
    apply gram_sdp_iff_linear_bit.mpr
    exact (linear_bit_achieves_iff_spectrum ha).mpr ⟨v, hv, hmass, le_rfl⟩
  obtain ⟨w, hw, hmass, hscore⟩ :=
    (linear_bit_achieves_iff_spectrum ha).mp (gram_sdp_iff_linear_bit.mp hbest)
  have hvalue := le_antisymm (spectral_bound w hw hmass) hscore
  exact ⟨w, hw, hmass, fun v hv hm => (spectral_bound v hv hm).trans hscore, fun p => by
    rw [hvalue]
    exact gram_sdp_iff_linear_bit.symm.trans (hOpt p)⟩

/-- With one query all legal spectra coincide, so the optimum is an explicit cosecant sum. -/
theorem linear_bit_one_query_cosecant {a : Nat} {p : ℝ} (ha : 0 < a) :
    LinearBitAchieves a (fun _ => 1) 1 p ↔ p ≤ oneQueryCosecantScore (retainedRank a) := by
  obtain ⟨w, _, hmass, _, hopt⟩ := linear_bit_spectrum_attains (m := 1) ha
  have hval : mixedSpectrum w = wordSpectrum 1 (fun _ => false) :=
    funext (one_query_convex_spectrum_singleton w hmass)
  rw [hopt, hval, spectrumParityScore, oneQueryCosecantScore, div_eq_inv_mul _ (2 * _), ← one_div]
  rw [one_query_cosecant_gain (by have := retainedRank_odd ha; omega)]

/-- The one-query advantage has leading term `(2 / π) * log L / L`. -/
theorem linear_bit_one_query_log_error {a : Nat} (ha : 0 < a) :
    let L : ℝ := (retainedRank a : ℝ) + 1
    |oneQueryCosecantScore (retainedRank a) - 1 / 2 - (2 / Real.pi) * Real.log L / L| ≤
      (Real.pi / 6 + 10 / Real.pi) / L := by
  dsimp only
  unfold oneQueryCosecantScore
  rw [add_sub_cancel_left]
  exact one_query_gain_log_error (by have := retainedRank_odd ha; omega)

theorem linear_bit_zero_rank {m : Nat} {p : ℝ} :
    LinearBitAchieves 0 (fun _ => m) 1 p ↔ p ≤ 1 := by
  rw [← phase_achieves_iff_linear_bit]
  constructor
  · rintro ⟨B, finite, P, out, hp⟩
    let _ : Fintype B := finite
    refine (hp 0).trans (eventProbability_le_one _ _ ?_)
    change ‖P.post 0 (phaseState _ P.initial)‖ = 1
    rw [LinearIsometry.norm_map, phase_state_norm, P.unit_initial]
  · intro hp
    let P : PhasePlan Unit 0 (fun _ => m) :=
      { initial := WithLp.toLp 2 fun _ => 1
        unit_initial := by rw [EuclideanSpace.norm_eq]; simp
        cuts := fun _ _ => []
        bounded := fun _ _ => Nat.zero_le _
        post := fun _ => LinearIsometry.id }
    refine ⟨Unit, inferInstance, P, fun _ => false, ?_⟩
    intro i
    have hi : i = 0 := by
      apply Fin.ext
      have := i.isLt
      change i.val = 0
      omega
    subst i
    simpa [P, PhasePlan.state, runPrefix, batchPhaseWord, phaseState, parityLabel, eventProbability] using hp

end NPOracle.PhaseGram
