import Theoretical.Quantum.OrderedSpectrumConeModel
import Theoretical.Quantum.OrderedSpectrumOptimum

open scoped BigOperators

namespace NPOracle.PhaseGram

open OrderedGramSDP

variable {a m : Nat}

private theorem normalized_representative_exists (w : LegalWord a m) :
    ∃ v : NormalizedWord a m, ∀ i, w.val i = Bool.xor (w.val 0) (v.val.val i) := by
  obtain ⟨cuts, hcuts, hw⟩ := legal_word_up_to_sign w
  obtain ⟨v, hv⟩ := subset_word_realized cuts hcuts
  refine ⟨⟨v, ?_⟩, ?_⟩
  · change v.val 0 = false
    simp [hv, subsetWord]
  · simpa [hv] using hw

private noncomputable def normalizeWord (w : LegalWord a m) : NormalizedWord a m :=
  (normalized_representative_exists w).choose

private theorem normalize_word_spectrum (w : LegalWord a m) (j : Fin (a + 1)) :
    wordSpectrum m (normalizeWord w).val.val j = wordSpectrum m w.val j := by
  have hnorm := (normalized_representative_exists w).choose_spec
  have hGram : (fun i k => (wordProduct w.val i k : ℂ)) =
      fun i k => (wordProduct (normalizeWord w).val.val i k : ℂ) := by
    funext i k
    unfold wordProduct
    rw [hnorm i, hnorm k]
    change ((sign (Bool.xor (w.val 0) ((normalizeWord w).val.val i)) *
        sign (Bool.xor (w.val 0) ((normalizeWord w).val.val k)) : ℝ) : ℂ) =
      ↑(sign ((normalizeWord w).val.val i) * sign ((normalizeWord w).val.val k))
    cases w.val 0 <;> cases (normalizeWord w).val.val i <;>
      cases (normalizeWord w).val.val k <;> simp [sign]
  apply Complex.ofReal_injective
  rw [← fourier_entry_word, ← hGram, fourier_entry_word]

private theorem push_weights {α β : Type} [Fintype α] [Fintype β]
    (f : α → β) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) :
    ∃ v : β → ℝ, (∀ i, 0 ≤ v i) ∧ (∑ i, v i) = 1 ∧
      ∀ g : β → ℝ, (∑ i, v i * g i) = ∑ i, w i * g (f i) := by
  classical
  let v (b : β) := ∑ i ∈ Finset.univ.filter (fun i => f i = b), w i
  have transfer (g : β → ℝ) : (∑ b, v b * g b) = ∑ i, w i * g (f i) := by
    unfold v
    simp only [Finset.sum_mul]
    calc
      _ = ∑ b : β, ∑ i ∈ Finset.univ.filter (fun i => f i = b), w i * g (f i) := by
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      _ = _ := Finset.sum_fiberwise (s := Finset.univ) f _
  have hvsum : (∑ i, v i) = ∑ i, w i := by
    simpa only [mul_one] using transfer (fun _ => 1)
  exact ⟨v, fun b => Finset.sum_nonneg fun i _ => hw i, hvsum.trans hsum, transfer⟩

/-- Fixing the first sign preserves every spectrum in the full legal convex hull. -/
theorem normalized_spectrum_iff (spectrum : Fin (a + 1) → ℝ) :
    (∃ w : LegalWord a m → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1 ∧
      spectrum = mixedSpectrum w) ↔
    ∃ w : NormalizedWord a m → ℝ, (∀ v, 0 ≤ w v) ∧ (∑ v, w v) = 1 ∧
      spectrum = normalizedMixedSpectrum w := by
  constructor
  · rintro ⟨w, hw, hsum, rfl⟩
    obtain ⟨v, hv, hmass, htrans⟩ := push_weights normalizeWord w hw hsum
    refine ⟨v, hv, hmass, funext fun j => ?_⟩
    symm
    simpa only [normalize_word_spectrum, normalizedMixedSpectrum, mixedSpectrum]
      using htrans (fun u => wordSpectrum m u.val.val j)
  · rintro ⟨w, hw, hsum, rfl⟩
    obtain ⟨v, hv, hmass, htrans⟩ := push_weights
      (fun u : NormalizedWord a m => u.val) w hw hsum
    exact ⟨v, hv, hmass, funext fun j => (htrans (fun u => wordSpectrum m u.val j)).symm⟩

private def BoundedCuts (a m : Nat) := {s : Finset (Fin a) // s.card ≤ m}

noncomputable instance : Fintype (BoundedCuts a m) := by
  unfold BoundedCuts
  exact Fintype.ofFinite _

private noncomputable def cutsOfNormalized (w : NormalizedWord a m) : BoundedCuts a m :=
  ⟨(legal_word_up_to_sign w.val).choose, (legal_word_up_to_sign w.val).choose_spec.1⟩

private theorem cuts_of_normalized_word (w : NormalizedWord a m) :
    subsetWord (cutsOfNormalized w).val = w.val.val := by
  funext i
  symm
  simpa only [cutsOfNormalized, w.property, Bool.false_xor] using
    (legal_word_up_to_sign w.val).choose_spec.2 i

private def boundedCutsBySize (a m : Nat) :
    BoundedCuts a m ≃ (Σ k : Fin (min m a + 1), {s : Finset (Fin a) // s.card = k.val}) where
  toFun s := ⟨⟨s.val.card, Nat.lt_succ_of_le
    (le_min s.property (by simpa using s.val.card_le_univ))⟩, ⟨s.val, rfl⟩⟩
  invFun s := ⟨s.2.val, s.2.property.trans_le ((Nat.le_of_lt_succ s.1.isLt).trans (min_le_left _ _))⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨k, hk⟩, s, hs⟩
    change s.card = k at hs
    subst k
    rfl

private theorem cuts_of_size_card (a k : Nat) :
    Fintype.card {s : Finset (Fin a) // s.card = k} = Nat.choose a k := by
  let e : {s : Finset (Fin a) // s.card = k} ≃
      ↥((Finset.univ : Finset (Fin a)).powersetCard k) :=
  {
    toFun s := ⟨s.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.property⟩⟩
    invFun s := ⟨s.val, (Finset.mem_powersetCard.mp s.property).2⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Choosing the first sign leaves at most one legal word per bounded flip set. -/
theorem normalized_word_card_bound (a m : Nat) :
    Fintype.card (NormalizedWord a m) ≤ ∑ k ∈ Finset.range (min m a + 1), Nat.choose a k := by
  have hinj : Function.Injective (cutsOfNormalized (a := a) (m := m)) := by
    intro x y h
    exact Subtype.ext (Subtype.ext ((cuts_of_normalized_word x).symm.trans
      (h ▸ cuts_of_normalized_word y)))
  calc
    _ ≤ Fintype.card (BoundedCuts a m) := Fintype.card_le_of_injective _ hinj
    _ = ∑ k : Fin (min m a + 1), Nat.choose a k.val := by
      rw [Fintype.card_congr (boundedCutsBySize a m), Fintype.card_sigma]
      exact Finset.sum_congr rfl fun k _ => cuts_of_size_card a k.val
    _ = _ := Fin.sum_univ_eq_sum_range (Nat.choose a) _

/-- Each nonnegative cone variable is bounded by the corresponding geometric mean,
and the geometric means themselves satisfy all cone constraints. -/
theorem spectrum_score_iff_cone {spectrum : Fin (a + 1) → ℝ} {p : ℝ}
    (hnonneg : ∀ j, 0 ≤ spectrum j) :
    p ≤ spectrumParityScore spectrum ↔
    ∃ t : Fin (a + 1) → ℝ, (∀ j, 0 ≤ t j) ∧
      (∀ j, (t j) ^ 2 ≤ spectrum j * spectrum (oppositeFrequency j)) ∧
      p ≤ 1 / 2 + (∑ j, t j) / (2 * (a + 1 : ℝ)) := by
  constructor
  · intro hp
    exact ⟨fun j => Real.sqrt (spectrum j * spectrum (oppositeFrequency j)),
      fun j => Real.sqrt_nonneg _,
      fun j => (Real.sq_sqrt (mul_nonneg (hnonneg j) (hnonneg (oppositeFrequency j)))).le, hp⟩
  · rintro ⟨t, hpos, hsq, hp⟩
    refine hp.trans (add_le_add_right (div_le_div_of_nonneg_right ?_ (by positivity)) _)
    apply Finset.sum_le_sum
    intro j _
    have heq := Real.sq_sqrt (mul_nonneg (hnonneg j) (hnonneg (oppositeFrequency j)))
    apply (sq_le_sq₀ (hpos j) (Real.sqrt_nonneg _)).mp
    rw [heq]
    exact hsq j

/-- The one-batch query threshold is feasible exactly when the normalized
weights and the rotated second-order cone constraints meet the threshold. -/
theorem linear_bit_achieves_iff_spectrum_cone {p : ℝ} (ha : 0 < a) :
    LinearBitAchieves a (fun _ => m) 1 p ↔ SpectrumConeFeasible (a := retainedRank a) (m := m) p := by
  rw [linear_bit_achieves_iff_spectrum ha]
  constructor
  · rintro ⟨w, hw, hmass, hp⟩
    obtain ⟨v, hv, hmass', he⟩ := (normalized_spectrum_iff (mixedSpectrum w)).mp
      ⟨w, hw, hmass, rfl⟩
    refine ⟨v, hv, hmass', (spectrum_score_iff_cone ?_).mp (he ▸ hp)⟩
    intro j
    exact Finset.sum_nonneg fun u _ => mul_nonneg (hv u) (word_spectrum_nonneg _ _ _)
  · rintro ⟨v, hv, hmass, hcone⟩
    obtain ⟨w, hw, hmass', he⟩ := (normalized_spectrum_iff (normalizedMixedSpectrum v)).mpr
      ⟨v, hv, hmass, rfl⟩
    exact ⟨w, hw, hmass', he ▸ (spectrum_score_iff_cone
      (fun j => Finset.sum_nonneg fun u _ => mul_nonneg (hv u) (word_spectrum_nonneg _ _ _))).mpr hcone⟩

end NPOracle.PhaseGram
