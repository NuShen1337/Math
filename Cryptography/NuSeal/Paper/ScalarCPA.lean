module

public import Paper.ScalarHybrid
public import Paper.ScalarVariation
public import Paper.ScalarCorrectness

@[expose] public section
namespace NuSeal.OriginalScalar
open BatchCCA FiniteLaw

noncomputable def keyLaw := (uniform : FiniteLaw KeyTape).push (fun w => (keygen w).1)
noncomputable def maskLaw := (uniform : FiniteLaw (Fin n → Word 1093)).push mask
noncomputable def errorLaw := (uniform : FiniteLaw (Row → Word 1089)).push
  (fun w i => (errorValue (w i) : ZMod q))
noncomputable def normalLaw : FiniteLaw Response :=
  ⟨noiseMass, noise_normalized.1, noise_normalized.2⟩

noncomputable def nativeTrial (test : Test) := keyLaw.avg fun pk => maskLaw.avg fun r =>
  errorLaw.avg fun e => test pk (fun i => (linear pk r i : ZMod q) + e i)

variable {A : Type} [Fintype A] [Nonempty A] {Q D : Nat}

omit [Nonempty A] in
theorem native_branch (adv : Adversary A Q D) (b : Bool) :
    cpaBranch (fun w => (keygen w).1) encrypt adv b = nativeTrial (testBranch adv b) := by
  simp only [nativeTrial, keyLaw, maskLaw, errorLaw, avg_push, avg_uniform, cpaBranch, testBranch]
  apply mean_congr; intro w
  conv_lhs => rw [move_mean, mean_prod]
  apply mean_congr; intro r
  conv_lhs => rw [mean_prod]
  apply mean_congr; intro e
  rw [move_mean (fun a s₀ s₁ u => ev (hit s₀) (sim (encrypt (keygen w).1)
    (gridCipher ((fun i => (linear (keygen w).1 (mask r) i : ZMod q) + (errorValue (e i) : ZMod q)) +
      offset (pick b s₀ s₁)) u) (adv (keygen w).1 a) [] [] none))]
  apply mean_congr; intro u; apply mean_congr; intro a; apply mean_congr; intro s₀; apply mean_congr; intro s₁
  rw [encrypt_response, response_cast]

private theorem avg_balance {I : Type} [Fintype I] (p : FiniteLaw I) (f g : I → ℝ) :
    (p.avg fun i => (f i+(1-g i))/2) = (p.avg f+(1-p.avg g))/2 := by
  simp only [avg, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, mul_add, mul_sub, mul_one,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, p.total]

private theorem replace_draw {I : Type} [Fintype I] (p q : FiniteLaw I) (f g : I → ℝ) (d : ℝ)
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (close : ∀ i, |f i - g i| ≤ d) :
    |p.avg f - q.avg g| ≤ p.tv q + d :=
  (abs_sub_le _ (q.avg f) _).trans (add_le_add (test_le_tv p q f h) (avg_close q f g d close))

theorem sampling_gap (test : Test) (bounds : ∀ pk y, 0 ≤ test pk y ∧ test pk y ≤ 1) :
    |nativeTrial test - lweReal test| ≤
      keyLaw.tv uniform + (maskLaw.tv uniform + errorLaw.tv normalLaw) := by
  let f (pk : PublicKey) (r : Mask) (e : Response) := test pk (fun i => (linear pk r i : ZMod q) + e i)
  have real : lweReal test = (uniform : FiniteLaw PublicKey).avg
      (fun pk => (uniform : FiniteLaw Mask).avg fun r => normalLaw.avg (f pk r)) := by
    simp only [avg_uniform]
    simp only [lweReal, normalLaw, avg, f]
  rw [real]
  unfold nativeTrial
  apply replace_draw
  · intro pk; exact avg_range _ fun r => avg_range _ fun e => bounds _ _
  · intro pk; apply replace_draw
    · intro r; exact avg_range _ fun e => bounds _ _
    · intro r; exact test_le_tv _ _ _ fun e => bounds _ _

private theorem game_gap (test : Test) (bounds : ∀ pk y, 0 ≤ test pk y ∧ test pk y ≤ 1)
    (fair : lweUniform test = 1/2) :
    2*|nativeTrial test - 1/2| ≤ 2*lweGap test +
      2*(keyLaw.tv uniform + (maskLaw.tv uniform + errorLaw.tv normalLaw)) := by
  have h := abs_sub_le (nativeTrial test) (lweReal test) (lweUniform test)
  change _ ≤ _ + lweGap test at h
  rw [fair] at h
  linarith [sampling_gap test bounds]

theorem cpa_lwe_bound (adv : Adversary A Q D) :
    |cpaBranch (fun w => (keygen w).1) encrypt adv false -
      cpaBranch (fun w => (keygen w).1) encrypt adv true| ≤
      2*lweGap (lweTest adv) + 2*(keyLaw.tv uniform + (maskLaw.tv uniform + errorLaw.tv normalLaw)) := by
  have balance : nativeTrial (lweTest adv) =
      (nativeTrial (testBranch adv false) + (1-nativeTrial (testBranch adv true)))/2 := by
    simp only [nativeTrial, lweTest, avg_balance]
  have doubled : |nativeTrial (testBranch adv false) - nativeTrial (testBranch adv true)| =
      2*|nativeTrial (lweTest adv)-1/2| := by
    rw [balance, show (nativeTrial (testBranch adv false)+(1-nativeTrial (testBranch adv true)))/2-1/2 =
      (nativeTrial (testBranch adv false)-nativeTrial (testBranch adv true))/2 by ring, abs_div]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  rw [native_branch, native_branch, doubled]
  exact game_gap _ (test_range adv) (uniform_fair adv)

private theorem chosen_fair (p : CPAPlayer A) : lweUniform (chosenTest p) = 1/2 := by
  unfold lweUniform chosenTest
  trans mean (fun _ : PublicKey => (1/2:ℝ))
  · apply mean_congr; intro pk
    let win (u : GridTape) (a : A) (b : Bool) (y : Response) :=
      indicator (p.guess pk a (gridCipher y u) == b)
    have hide (u : GridTape) (a : A) (b : Bool) :
        (mean fun y : Response => win u a b (y + offset (p.message pk a b))) = mean (win u a b) :=
      mean_equiv (Equiv.addRight (offset (p.message pk a b))) (win u a b)
    have fair (u : GridTape) (a : A) : (mean fun b => mean (win u a b)) = 1/2 := by
      rw [mean_comm]
      trans mean (fun _ : Response => (1/2:ℝ))
      · apply mean_congr; intro y; dsimp only [win]
        cases p.guess pk a (gridCipher y u) <;> norm_num [mean, Fintype.sum_bool, indicator]
      · exact mean_const _
    change (mean fun y : Response => mean fun u : GridTape => mean fun a : A =>
      mean fun b : Bool => win u a b (y + offset (p.message pk a b))) = _
    rw [← move_mean]
    simp only [hide, fair, mean_const]
  · exact mean_const _

theorem chosen_cpa (p : CPAPlayer A) :
    2*|chosenWin p - 1/2| ≤ 2*lweGap (chosenTest p) +
      2*(keyLaw.tv uniform + (maskLaw.tv uniform + errorLaw.tv normalLaw)) := by
  have native : chosenWin p = nativeTrial (chosenTest p) := by
    simp only [chosenWin, chosenTest, nativeTrial, keyLaw, maskLaw, errorLaw, avg_push, avg_uniform,
      mean_prod, encrypt_response, response_cast]
  rw [native]
  refine game_gap _ (fun pk y => ?_) (chosen_fair p)
  unfold chosenTest
  simp only [← avg_uniform]
  exact avg_range _ fun _ => avg_range _ fun _ => avg_range _ fun _ => ind_range _

end NuSeal.OriginalScalar
