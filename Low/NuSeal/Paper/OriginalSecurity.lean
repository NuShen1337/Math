module

public import Paper.ScalarResidues
public import Paper.ScalarTail
public import Paper.CCAEndToEnd

@[expose] public section
namespace NuSeal.OriginalScalar
open BatchCCA FiniteLaw

noncomputable def wordErrorLaw :=
  (uniform : FiniteLaw (Word 1089)).push fun w => (errorValue w : ZMod q)
noncomputable def roundedLaw : FiniteLaw (ZMod q) :=
  ⟨gaussianMass, gaussian_normalized.1, gaussian_normalized.2⟩

theorem error_tensor : errorLaw.tv normalLaw ≤ (m+bits : Nat) * wordErrorLaw.tv roundedLaw := by
  have actual : errorLaw = wordErrorLaw.iid Row := by
    unfold errorLaw wordErrorLaw
    rw [← iid_push, iid_uniform]
  have reference : normalLaw = roundedLaw.iid Row := by ext e; rfl
  rw [actual, reference]
  simpa only [Fintype.card_fin] using iid_tv (I := Row) wordErrorLaw roundedLaw

set_option exponentiation.threshold 2048

abbrev GridResidues := Row → Fin q

private noncomputable def gridLaw := (uniform : FiniteLaw GridTape).push
  (fun a i => residueWord (NeZero.pos q) (a i).toFin)

/-- The bounded failure event, evaluated by the original decoder after grid quantization. -/
noncomputable def failureTest (pk : PublicKey) (x : Secret) (s : Word bits)
    (r : Mask) (e : Response) (z : GridResidues) : ℝ :=
  let y : Response := fun i => (linear pk r i : ZMod q) + e i
  indicator (decide (decode x (gridCipher (y + offset s) (fun i => BitVec.ofNat 1094 (z i).val)) ≠ some s))

/-- Only the error and grid laws are changed. The shared mask follows the native finite sampler. -/
noncomputable def idealFailure (pk : PublicKey) (x : Secret) (s : Word bits) : ℝ :=
  maskLaw.avg fun r => normalLaw.avg fun e => uniform.avg (failureTest pk x s r e)

private theorem grid_canonical (y : Response) (u : GridTape) :
    gridCipher y u = gridCipher y (fun i => BitVec.ofNat 1094 ((u i).toNat % q)) := by
  funext i; unfold gridCipher roundGrid
  have small := Nat.mod_lt (u i).toNat (NeZero.pos q)
  have fits : (u i).toNat % q < 2^1094 := small.trans_le (by norm_num [q])
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt small]

/-- Total variation is applied to a [0,1]-valued event, including any grid wraparound. -/
theorem failure_coupling (pk : PublicKey) (x : Secret) (s : Word bits) :
    |batchFailure pk x s - idealFailure pk x s| ≤
      (m+bits : Nat) * wordErrorLaw.tv roundedLaw + 1/(2:ℝ)^1044 := by
  let f := failureTest pk x s
  have native : batchFailure pk x s = maskLaw.avg (fun r => errorLaw.avg fun e => gridLaw.avg (f r e)) := by
    simp only [maskLaw, errorLaw, gridLaw, avg_push, avg_uniform, batchFailure, mean_prod]
    apply mean_congr; intro a; apply mean_congr; intro b; apply mean_congr; intro c
    rw [encrypt_response, response_cast, grid_canonical _ c]
    rfl
  rw [native]
  unfold idealFailure
  apply avg_close
  intro r
  have tri := abs_sub_le (errorLaw.avg fun e => gridLaw.avg (f r e))
    (normalLaw.avg fun e => gridLaw.avg (f r e)) (normalLaw.avg fun e => uniform.avg (f r e))
  apply tri.trans
  apply add_le_add
  · exact (test_le_tv _ _ _ (fun e => avg_range _ fun z => ind_range _)).trans error_tensor
  · exact avg_close _ _ _ _ (fun e => (test_le_tv _ _ _ (fun _ => ind_range _)).trans grid_bias.le)

noncomputable def samplingLoss :=
  keyLaw.tv uniform + 1/(2:ℝ)^1044 + (m+bits : Nat) * wordErrorLaw.tv roundedLaw

/-- Gaussian optimizer in integer residual units. The finite moment bound works at any positive tilt. -/
noncomputable def paperTilt : ℝ := 17179709191 /
  (grid * (1+(1600:ℝ)^2) * ((sigma:ℝ)^2 + (q:ℝ)^2/(4*(grid:ℝ)^2)))

noncomputable def perKeyBound (pk : PublicKey) (x : Secret) (s : Word bits) :=
  min (tailBound pk x s paperTilt)
    (idealFailure pk x s + ((m+bits : Nat) * wordErrorLaw.tv roundedLaw + 1/(2:ℝ)^1044))

noncomputable def profileError := Finset.univ.sup' Finset.univ_nonempty fun v : KeyTape × Word bits =>
  perKeyBound (keygen v.1).1 (keygen v.1).2 v.2

theorem fixed_key_bound (w : KeyTape) (s : Word bits) :
    batchFailure (keygen w).1 (keygen w).2 s ≤ profileError := by
  apply le_trans _ (Finset.le_sup' (f := fun v : KeyTape × Word bits =>
    perKeyBound (keygen v.1).1 (keygen v.1).2 v.2) (Finset.mem_univ (w,s)))
  apply le_min
  · exact batch_tail _ _ (keygen_legal w) s _ (by unfold paperTilt; positivity)
  · have h := (abs_le.mp (failure_coupling (keygen w).1 (keygen w).2 s)).2
    linarith

private theorem sampling_le : 2*(keyLaw.tv uniform + (maskLaw.tv uniform + errorLaw.tv normalLaw))
    ≤ 2*samplingLoss := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold samplingLoss
  rw [add_assoc (keyLaw.tv uniform)]
  exact add_le_add le_rfl (add_le_add mask_bias.le error_tensor)

variable {A : Type} [Fintype A] [Nonempty A] {Q D : Nat}

theorem scalar_cpa (adv : Adversary A Q D) :
    |cpaBranch (fun w => (keygen w).1) encrypt adv false -
      cpaBranch (fun w => (keygen w).1) encrypt adv true| ≤ 2*lweGap (lweTest adv) + 2*samplingLoss := by
  exact (cpa_lwe_bound adv).trans (add_le_add le_rfl sampling_le)

theorem chosen_profile (p : CPAPlayer A) :
    2*|chosenWin p - 1/2| ≤ 2*lweGap (chosenTest p) + 2*samplingLoss :=
  (chosen_cpa p).trans (add_le_add le_rfl sampling_le)

theorem _root_.Solution.scalar_cca2_lwe (adv : Adversary A Q D) :
    |realWin keygen encrypt decode adv - 1/2| ≤ 2*lweGap (lweTest adv) + 2*samplingLoss +
      ((Q:ℝ)+D)/(2:ℝ)^bits + Q*profileError := by
  have nonneg : 0 ≤ profileError := le_trans
    (show 0 ≤ batchFailure (keygen default).1 (keygen default).2 0 from
      (mean_const 0).symm.le.trans (mean_mono fun _ => (ind_range _).1))
    (fixed_key_bound _ _)
  have h := Solution.adaptive_cca2 keygen encrypt decode adv profileError nonneg fixed_key_bound
  rw [add_div]
  linarith [scalar_cpa adv]

end NuSeal.OriginalScalar
