import Theoretical.CCA2.Games.NativeCCANativeStatisticalBound

/-! Global finite CCA-to-CPA composition under the original full key law.
The attacker receives only PK and its own sampled context. The seed and the
secret key are not arguments of its programs or of the concrete collector.
One coordinate is selected after averaging, never per sampled key or seed.
-/
namespace NuSeal.NativeCCA.GlobalReduction
open FiniteRealLaw Interaction InteractionLazy

theorem mean_half_gap_on_support {Omega : Type*} [Fintype Omega]
    (mu : FiniteRealLaw Omega) (p0 p1 error : Omega → ℝ)
    (h : ∀ w, 0 < mu.weight w → |(p1 w-p0 w)/2| ≤ error w) :
    |(mu.expect p1-mu.expect p0)/2| ≤ mu.expect error := by
  have ht := mu.expect_abs_sub_le p1 p0 (fun w => |p1 w-p0 w|) (fun _ => le_rfl)
  have hp : mu.expect (fun w => |p1 w-p0 w|) ≤ mu.expect (fun w => 2*error w) := by
    apply expect_mono_on_support
    intro w hw
    have hh := h w hw
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
    linarith
  rw [expect_const_mul] at hp
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

variable {Key PK Coin Core Context State : Type*}
  [Fintype Key] [Fintype PK] [Fintype Coin] [Nonempty Coin]
  [Fintype Core] [DecidableEq Core] [Fintype Context]
  {ell tagBits q0 d0 q1 d1 : Nat}

abbrev First (PK Coin Core Context State : Type*) (ell tagBits q0 d0 : Nat) :=
  PK → Context → Program (Word ell) (Fin ell → Coin) (Fin ell → Core) (Word tagBits) (FirstResult State) q0 d0
abbrev Second (PK Coin Core Context State : Type*) (ell tagBits q1 d1 : Nat) :=
  PK → Context → State → Ciphertext (Fin ell → Core) (Word tagBits) →
    Program (Word ell) (Fin ell → Coin) (Fin ell → Core) (Word tagBits) Bool q1 d1

noncomputable def realMean (keys : FiniteRealLaw Key) (context : FiniteRealLaw Context)
    (publicKey : Key → PK) (enc : PK → Bool → Coin → Core) (dec : Key → Core → Option Bool)
    (first : First PK Coin Core Context State ell tagBits q0 d0)
    (second : Second PK Coin Core Context State ell tagBits q1 d1) (branch : Bool) : ℝ :=
  keys.expect fun key => (uniform (Word ell)).expect fun seed => context.expect fun ctx =>
    GameGap.realProbability (encryptWord (enc (publicKey key))) (decodeWord (dec key)) seed branch
      (first (publicKey key) ctx) (second (publicKey key) ctx)

noncomputable def hitMean (keys : FiniteRealLaw Key) (context : FiniteRealLaw Context)
    (publicKey : Key → PK) (enc : PK → Bool → Coin → Core)
    (first : First PK Coin Core Context State ell tagBits q0 d0)
    (second : Second PK Coin Core Context State ell tagBits q1 d1) : ℝ :=
  keys.expect fun key => (uniform (Word ell)).expect fun seed => context.expect fun ctx =>
    GameGap.hitProbability (encryptWord (enc (publicKey key))) seed
      (first (publicKey key) ctx) (second (publicKey key) ctx)

noncomputable def collect (context : FiniteRealLaw Context) (enc : PK → Bool → Coin → Core)
    (fallback : Bundle (Fin ell → Coin) (Word tagBits))
    (first : First PK Coin Core Context State ell tagBits q0 d0)
    (second : Second PK Coin Core Context State ell tagBits q1 d1)
    (pk : PK) (core : Fin ell → Core) : FiniteRealLaw (ListCPA.Queries (Word ell) (q0+q1)) :=
  ConcreteCollector.collector context (uniform (Bundle (Fin ell → Coin) (Word tagBits)))
    (uniform (Word tagBits × Bool × Word tagBits)) (encryptWord (enc pk)) fallback (first pk) (second pk) core

omit [Fintype PK] [Fintype Core] in
theorem averaged_statistical_bound (keys : FiniteRealLaw Key) (context : FiniteRealLaw Context)
    (publicKey : Key → PK) (enc : PK → Bool → Coin → Core) (dec : Key → Core → Option Bool)
    (fallback : Bundle (Fin ell → Coin) (Word tagBits))
    (first : First PK Coin Core Context State ell tagBits q0 d0)
    (second : Second PK Coin Core Context State ell tagBits q1 d1)
    (delta : ℝ) (hdelta : 0 ≤ delta)
    (hbit : ∀ key, 0 < keys.weight key → ∀ bit,
      (uniform Coin).prob (fun tape => dec key (enc (publicKey key) bit tape) ≠ some bit) ≤ delta) :
    |(realMean keys context publicKey enc dec first second true -
      realMean keys context publicKey enc dec first second false)/2| ≤
      hitMean keys context publicKey enc first second + ((q0+q1+1 : Nat) : ℝ)*ell*delta +
        ((d0+d1 : Nat) : ℝ)*((2:ℝ)^tagBits)⁻¹ := by
  let law := keys.joint (fun _ => (uniform (Word ell)).joint (fun _ => context))
  let error := fun row : Key × Word ell × Context =>
    GameGap.hitProbability (encryptWord (enc (publicKey row.1))) row.2.1
      (first (publicKey row.1) row.2.2) (second (publicKey row.1) row.2.2) +
      ((q0+q1+1 : Nat) : ℝ)*ell*delta + ((d0+d1 : Nat) : ℝ)*((2:ℝ)^tagBits)⁻¹
  let p := fun branch (row : Key × Word ell × Context) =>
    GameGap.realProbability (encryptWord (enc (publicKey row.1))) (decodeWord (dec row.1)) row.2.1 branch
      (first (publicKey row.1) row.2.2) (second (publicKey row.1) row.2.2)
  have hp : ∀ row, 0 < law.weight row → |(p true row-p false row)/2| ≤ error row := by
    intro row hrow
    have hk : 0 < keys.weight row.1 := joint_positive_first_weight _ _ _ _ hrow
    exact ActualTagBound.finite_word_cca_bound (enc (publicKey row.1)) (dec row.1) fallback row.2.1
      (first (publicKey row.1) row.2.2) (second (publicKey row.1) row.2.2) delta hdelta (hbit row.1 hk)
  have h := mean_half_gap_on_support law (p false) (p true) error hp
  simpa only [law,p,error,expect_joint,expect_add,expect_const,realMean,hitMean] using h

omit [Fintype Key] [Fintype Context] [Fintype PK] [DecidableEq Core] in
theorem word_law_expect (enc : PK → Bool → Coin → Core) (pk : PK) (seed : Word ell)
    (test : (Fin ell → Core) → ℝ) :
    (ListHybrid.wordEnc (uniform Coin) enc pk seed).expect test =
      (uniform (Fin ell → Coin)).expect (fun tape => test (encryptWord (enc pk) seed tape)) := by
  simp only [ListHybrid.wordEnc,expect_map,iid]
  rw [← uniform_pi]
  rfl

/-- Exact projection from the full key law to the public-key law. Secret
samples remain in realMean but are absent from the CPA collector's inputs. -/
theorem hitMean_eq_collector (keys : FiniteRealLaw Key) (context : FiniteRealLaw Context)
    (publicKey : Key → PK) (enc : PK → Bool → Coin → Core)
    (fallback : Bundle (Fin ell → Coin) (Word tagBits))
    (first : First PK Coin Core Context State ell tagBits q0 d0)
    (second : Second PK Coin Core Context State ell tagBits q1 d1) :
    hitMean keys context publicKey enc first second =
      ListCPA.hitProbability (keys.map publicKey) (ListHybrid.wordEnc (uniform Coin) enc)
        (collect context enc fallback first second) := by
  unfold hitMean ListCPA.hitProbability
  rw [expect_map]
  apply expect_congr
  intro key
  apply expect_congr
  intro seed
  rw [word_law_expect]
  have h := ChallengeCoupling.common_hit_is_concrete_collector context
    (encryptWord (enc (publicKey key))) seed fallback (first (publicKey key)) (second (publicKey key))
  rw [prob_joint] at h
  exact h

/-- A single globally selected coordinate for the complete averaged native
IND experiment. Neither the key sample, seed nor attack tape selects j.
The remaining obligation is an efficient native realization of this already
constructed finite response, not an assumed CCA or list-hit inequality. -/
theorem global_finite_cca_to_bit [NeZero ell]
    (keys : FiniteRealLaw Key) (context : FiniteRealLaw Context)
    (publicKey : Key → PK) (enc : PK → Bool → Coin → Core) (dec : Key → Core → Option Bool)
    (fallback : Bundle (Fin ell → Coin) (Word tagBits))
    (first : First PK Coin Core Context State ell tagBits q0 d0)
    (second : Second PK Coin Core Context State ell tagBits q1 d1)
    (delta : ℝ) (hdelta : 0 ≤ delta)
    (hbit : ∀ key, 0 < keys.weight key → ∀ bit,
      (uniform Coin).prob (fun tape => dec key (enc (publicKey key) bit tape) ≠ some bit) ≤ delta) :
    ∃ j : Fin ell,
    |(realMean keys context publicKey enc dec first second true -
      realMean keys context publicKey enc dec first second false)/2| ≤
      2*ell*|signedAdvantage
        (ListHybrid.fixedBitLaw (keys.map publicKey) (uniform Coin) enc (collect context enc fallback first second) j false)
        (ListHybrid.fixedBitLaw (keys.map publicKey) (uniform Coin) enc (collect context enc fallback first second) j true) id| +
      ((q0+q1 : Nat) : ℝ)/(2:ℝ)^ell + ((q0+q1+1 : Nat) : ℝ)*ell*delta +
        ((d0+d1 : Nat) : ℝ)*((2:ℝ)^tagBits)⁻¹ := by
  have h := averaged_statistical_bound keys context publicKey enc dec fallback first second delta hdelta hbit
  rw [hitMean_eq_collector keys context publicKey enc fallback first second] at h
  obtain ⟨j,hj⟩ := ListHybrid.exists_fixed_coordinate (keys.map publicKey) (uniform Coin) enc
    (collect context enc fallback first second)
  exact ⟨j,by linarith⟩

end NuSeal.NativeCCA.GlobalReduction
