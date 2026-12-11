import Solution

open NuSeal NuSeal.BatchCCA NuSeal.OriginalScalar

namespace Audit.Original

private def oneKey : PublicKey := (fun _ _ => 1, fun _ _ => 1)
private def unitColumn : Secret := fun _ i => if i = 0 then 1 else 0
private def dense : Secret := fun _ _ => 1

private theorem unit_legal : LegalKey oneKey unitColumn := by
  constructor
  · intro j; simp [coeffNormSq, unitColumn, ite_pow]
  · intro i j; simp [oneKey, unitColumn, apply_ite]

example (s : Word bits) : batchFailure oneKey unitColumn s = 0 := by
  apply small_l1_exact _ _ unit_legal
  intro j; simp [unitColumn, apply_ite]

-- Changing the syndrome while keeping the same candidate must reject it.
example : ¬ LegalKey ((fun _ _ => 0), (fun _ _ => 1)) unitColumn := by
  intro h
  have bad := h.2 0 0
  exact (by decide : (1:ZMod q) ≠ 0) (by simpa [Fin.val_one] using bad)

-- The sparse zero-failure theorem really excludes some legal keys.
example : LegalKey (0,0) dense ∧ ¬ (∀ j, ∑ i, |dense j i| ≤ 2334) := by
  constructor
  · constructor
    · intro j; norm_num [coeffNormSq, dense, m]
    · intro i j; simp [dense]
  · intro h; have := h 0; norm_num [dense,m] at this

-- Tie the audited probability and gap to independently written expressions.
example (pk : PublicKey) (x : Secret) (s : Word bits) : batchFailure pk x s =
    mean (fun t : EncryptionTape => indicator (decide (decode x (encrypt pk s t) ≠ some s))) := rfl
example (f : Test) : lweGap f = |lweReal f - lweUniform f| := rfl

example (v : ℝ) : lweReal (fun _ _ => v) = v ∧ lweUniform (fun _ _ => v) = v := by
  simp [lweReal, lweUniform, ← Finset.sum_mul, noise_normalized.2]

example {A : Type} [Fintype A] [Nonempty A] {Q D : Nat} (adv : Adversary A Q D) :
    |realWin keygen encrypt decode adv - 1/2| ≤ 2*|lweReal (lweTest adv) - lweUniform (lweTest adv)| +
      2*(keyLaw.tv FiniteLaw.uniform + 1/(2:ℝ)^1044 + (m+bits : Nat)*wordErrorLaw.tv roundedLaw) +
      ((Q:ℝ)+D)/(2:ℝ)^256 + Q*profileError := Solution.scalar_cca2_lwe adv

example (msgs : PublicKey → Unit → Bool → Word bits) :
    chosenWin (⟨msgs, fun _ _ _ => true⟩ : CPAPlayer Unit) = 1/2 := by
  unfold chosenWin
  have fair : (mean fun b : Bool => indicator (true == b)) = 1/2 := by
    norm_num [mean, Fintype.sum_bool, indicator]
  simp only [fair, mean_const]

/-- The real noise law differs from the uniform noise law at the central cell. -/
example : gaussianMass 0 ≠ 1/(q:ℝ) := gaussian_central.ne'

/-- The zero-matrix, zero-response event has different mass in the two experiments. -/
private noncomputable def zeroPair : Test := fun pk y => if pk = (0,0) ∧ y = 0 then 1 else 0

example : 0 < lweGap zeroPair := by
  classical
  have lin (r : Mask) (i : Row) : linear (0,0) r i = 0 := by
    simp [linear, entry]
  have realTest (pk : PublicKey) : (mean fun r : Mask => ∑ e : Response, noiseMass e *
      zeroPair pk (fun i => (linear pk r i : ZMod q) + e i)) =
      if pk = (0,0) then noiseMass 0 else 0 := by
    by_cases h : pk = (0,0)
    · subst pk; simp [zeroPair, lin, mul_ite]
    · simp only [zeroPair, h, false_and, ite_false, mul_zero, Finset.sum_const_zero, mean_const]
  have unifTest (pk : PublicKey) : mean (zeroPair pk) =
      if pk = (0,0) then 1/(Fintype.card Response:ℝ) else 0 := by
    by_cases h : pk = (0,0)
    · simp only [zeroPair, h, true_and, mean, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · change (mean fun y => zeroPair pk y) = _
      simp only [zeroPair, h, false_and, ite_false, mean_const]
  have central : 1/(Fintype.card Response:ℝ) < noiseMass 0 := by
    simp only [noiseMass, Pi.zero_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fun, ZMod.card, Nat.cast_pow, ← one_div_pow]
    exact pow_lt_pow_left₀ gaussian_central (by positivity) Fintype.card_ne_zero
  unfold lweGap lweReal lweUniform
  rw [show (mean fun pk => mean fun r : Mask => ∑ e : Response, noiseMass e *
      zeroPair pk (fun i => (linear pk r i : ZMod q) + e i)) = _ from mean_congr realTest]
  rw [show (mean fun pk => mean (zeroPair pk)) = _ from mean_congr unifTest]
  simp only [mean, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt (div_lt_div_of_pos_right central (by positivity))))

-- Require precisely the native strict inequality for arbitrary legal keys and fixed seeds.
example (pk : PublicKey) (x : Secret) (hx : LegalKey pk x) (s : Word 256) :
    (mean fun t : EncryptionTape => indicator (decide (decode x (encrypt pk s t) ≠ some s))) <
      1/(2:ℝ)^273 := Solution.scalar_correctness_273 pk x hx s

example : (40234:ℝ) *
    ((FiniteLaw.uniform : FiniteLaw (Word 1089)).push (fun w => (errorValue w : ZMod q))).tv
    (⟨gaussianMass, gaussian_normalized.1, gaussian_normalized.2⟩ : FiniteLaw (ZMod q)) <
      1/(2:ℝ)^1044 := full_error_sampler_bias

-- Four coefficients of 800 reach the exact radius and exceed the sparse bound.
section
set_option maxRecDepth 4096

private def boundaryColumn : Secret := fun _ i => if i < (4 : Fin m) then 800 else 0

private theorem sum_four (c : ℤ) : (∑ i : Fin m, if i < 4 then c else 0) = 4*c := by
  rw [← Finset.sum_filter]
  have e : Finset.univ.filter (fun i : Fin m => i < 4) = Finset.Iio 4 := by ext; simp
  rw [e, Finset.sum_const, Fin.card_Iio]
  norm_num [m, nsmul_eq_mul]

private theorem boundary_norm (j : Fin bits) : coeffNormSq (boundaryColumn j) = 1600^2 := by
  norm_num [coeffNormSq, boundaryColumn, ite_pow, sum_four, m]

example (s : Word 256) : LegalKey (0,0) boundaryColumn ∧ coeffNormSq (boundaryColumn 0) = 1600^2 ∧
    (∑ i, |boundaryColumn 0 i|) = 3200 ∧ batchFailure (0,0) boundaryColumn s < 1/(2:ℝ)^273 := by
  have h : LegalKey (0,0) boundaryColumn := ⟨fun j => (boundary_norm j).le, by intro i j; simp⟩
  refine ⟨h, boundary_norm 0, ?_, Solution.scalar_correctness_273 _ _ h s⟩
  norm_num [boundaryColumn, apply_ite abs, sum_four, m]

end

-- These types state both target games independently of the named profile propositions.
example {R : Type} [Fintype R] [Nonempty R] (p : CPAPlayer R) :
    2*|chosenWin p - 1/2| ≤ 2*|lweReal (chosenTest p)-lweUniform (chosenTest p)| +
      774/(2:ℝ)^1044 := Solution.scalar_chosen_cpa_774 p

example {R : Type} [Fintype R] [Nonempty R] {Q D : ℕ} (adv : Adversary R Q D) :
    |realWin keygen encrypt decode adv-1/2| ≤ 2*|lweReal (lweTest adv)-lweUniform (lweTest adv)| +
      774/(2:ℝ)^1044 + ((Q:ℝ)+D)/(2:ℝ)^256 + Q/(2:ℝ)^273 := Solution.scalar_cca2_774 adv

end Audit.Original
