import Theoretical.CCA2.Implementation.NativeCCATagInterpreter
import Theoretical.CCA2.Games.NativeCCAHonestCorrectness

/-! Actual two-stage hidden-tag bound. Both tag classes share one independent
table, and each decryption request selects at most one still-hidden address.
The result charges D/|Tag|, without two separate D-sized union bounds.
-/
namespace NuSeal.NativeCCA.ActualTagBound
open FiniteRealLaw Interaction InteractionLazy TagOracle TagInterpreter

variable {Seed Tape Core Tag State : Type*}
  [DecidableEq Seed] [DecidableEq Core] [DecidableEq Tag]
  {q0 d0 q1 d1 : Nat}

def compileHonest (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (base : Base Seed Tape) (fallback : Tag) (star : Seed) (branch : Bool)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1) :
    RejectPath.Tree (TagWitness.Key Seed) Tag Unit (3*(q0+q1)+2) (d0+d1) :=
  castTree (by omega) (by omega) (compileThen enc dec base fallback star none
    (fun result seeds cache =>
      let masked := chosen branch result.1 ^^ (base star).2
      readChallenge star masked fun confirmation authentication =>
        let challenge : Ciphertext Core Tag := ⟨enc star (base star).1,confirmation,masked,authentication⟩
        compileThen enc dec base fallback star (some challenge) (rQ := 0) (rD := 0)
          (fun _ _ _ => .done ()) (second result.2 challenge) seeds
          (exposeChallenge cache star masked confirmation authentication))
    first [] LazyOracle.empty)

/-- Exact flag equality under the actual honest challenge generation and
both adaptive stages. Neither table simulation nor the ghost compiler may
branch on an unseen tag or on a probe's success bit. -/
theorem compileHonest_flag (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (base : Base Seed Tape) (fallback : Tag) (star : Seed) (branch : Bool)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1)
    (tags : Tags Seed Tag) :
    (RejectPath.execute (compileHonest enc dec base fallback star branch first second) LazyOracle.empty tags).2.2 =
      (monitorCCA enc dec (oracles (join base tags)) star branch first second).2.hiddenTag := by
  let tailFlag : FirstResult State → List Seed → Bool := fun result seeds =>
    let challenge := encrypt enc (oracles (join base tags)) star (chosen branch result.1)
    (monitor enc dec (oracles (join base tags)) star (some challenge)
      (second result.2 challenge) seeds).2.hiddenTag
  unfold compileHonest
  rw [execute_cast]
  have hh := compileThen_flag enc dec base fallback star none (Out := Unit)
    (rQ := 3*q1+2) (rD := d1)
    (fun result seeds cache =>
      let masked := chosen branch result.1 ^^ (base star).2
      readChallenge star masked fun confirmation authentication =>
        let challenge : Ciphertext Core Tag := ⟨enc star (base star).1,confirmation,masked,authentication⟩
        compileThen enc dec base fallback star (some challenge) (rQ := 0) (rD := 0)
          (fun _ _ _ => .done ()) (second result.2 challenge) seeds
          (exposeChallenge cache star masked confirmation authentication)) tailFlag tags
    (fun result seeds cache ha hd => ?_) first [] LazyOracle.empty
    (by intro key value h; cases h) (empty_domain star)
  · exact hh
  · simp only [execute_readChallenge _ _ _ cache tags ha]
    let masked := chosen branch result.1 ^^ (base star).2
    let challenge : Ciphertext Core Tag :=
      ⟨enc star (base star).1,tags (.inl star),masked,tags (.inr (star,masked))⟩
    let nextCache := exposeChallenge cache star masked (tags (.inl star)) (tags (.inr (star,masked)))
    have hnA : Agrees nextCache tags := agrees_expose_challenge cache tags ha star masked
    have hnD : Domain nextCache seeds star (some challenge) := domain_expose_challenge cache seeds star hd challenge
    have ht := compileThen_flag enc dec base fallback star (some challenge)
      (rQ := 0) (rD := 0) (fun _ _ _ => RejectPath.Tree.done ()) (fun _ _ => false) tags
      (by intros; rfl) (second result.2 challenge) seeds nextCache hnA hnD
    simpa only [Bool.or_false,tailFlag,challenge,masked,nextCache,encrypt,oracles,join] using ht

omit [DecidableEq Tag] in
theorem tag_completion_empty [Fintype Seed] [Fintype Tag] [Nonempty Tag] :
    ResidualOracle.completion (uniform Tag) (LazyOracle.empty : Cache Seed Tag) = uniform (Tags Seed Tag) := by
  apply eq_of_expect_eq
  intro test
  have hfill : ResidualOracle.fill (LazyOracle.empty : Cache Seed Tag) = id := by
    funext tags key
    rfl
  simp only [ResidualOracle.completion,expect_map,hfill,id_eq]
  rw [← uniform_pi]

/-- Uniform hidden tags with G/H and the key fixed as independent context.
The concrete interpreter selects only one probe per decryption request. -/
theorem fixed_base_tag_probability_le [Fintype Seed] [Fintype Tag] [Nonempty Tag]
    (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (base : Base Seed Tape) (fallback : Tag) (star : Seed) (branch : Bool)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1) :
    (uniform (Tags Seed Tag)).prob (fun tags =>
      (monitorCCA enc dec (oracles (join base tags)) star branch first second).2.hiddenTag = true) ≤
      ((d0+d1 : Nat) : ℝ) / Fintype.card Tag := by
  have h := RejectPath.adaptive_probe_bound (compileHonest enc dec base fallback star branch first second)
    LazyOracle.empty
  rw [tag_completion_empty] at h
  simpa only [compileHonest_flag] using h

/-- Full actual random-function experiment. The G/H and J/T product law is
proved by an explicit bijection, so no conditional independence is assumed. -/
theorem actual_tag_probability_le [Fintype Seed] [Fintype Tape] [Fintype Tag]
    [Nonempty Tape] [Nonempty Tag]
    (enc : Seed → Tape → Core) (dec : Core → Option Seed) (fallback : Tag) (star : Seed) (branch : Bool)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1) :
    (uniform (Seed → Bundle Tape Tag)).prob (fun full =>
      (monitorCCA enc dec (oracles full) star branch first second).2.hiddenTag = true) ≤
      ((d0+d1 : Nat) : ℝ) / Fintype.card Tag := by
  unfold prob
  rw [uniform_join_expect]
  apply expect_le_const
  intro base
  have h := fixed_base_tag_probability_le enc dec base fallback star branch first second
  unfold prob at h
  convert h using 1
  apply expect_congr
  intro tags
  unfold FiniteRealLaw.indicator
  rfl

/-- The concrete CCA half-gap with both actual statistical monitor terms
discharged. The remaining hit term is already tied to the concrete collector. -/
theorem finite_cca_bound [Fintype Seed] [Fintype Tape] [Fintype Tag]
    [Nonempty Tape] [Nonempty Tag]
    (enc : Seed → Tape → Core) (dec : Core → Option Seed) (fallback : Bundle Tape Tag)
    (star : Seed)
    (first : Program Seed Tape Core Tag (FirstResult State) q0 d0)
    (second : State → Ciphertext Core Tag → Program Seed Tape Core Tag Bool q1 d1)
    (delta : ℝ) (hdelta : 0 ≤ delta)
    (hone : ∀ seed, (uniform Tape).prob (fun tape => dec (enc seed tape) ≠ some seed) ≤ delta) :
    |(GameGap.realProbability enc dec star true first second -
      GameGap.realProbability enc dec star false first second)/2| ≤
      GameGap.hitProbability enc star first second + ((q0+q1+1 : Nat) : ℝ)*delta +
        ((d0+d1 : Nat) : ℝ) / Fintype.card Tag := by
  have h := HonestCorrectness.cca_gap_with_query_local_correctness enc dec fallback star first second delta hdelta hone
  have ht0 := actual_tag_probability_le enc dec fallback.2.1 star false first second
  have ht1 := actual_tag_probability_le enc dec fallback.2.1 star true first second
  linarith

/-- Explicit bit-tag specialization. This is D*2^-tagBits, not 2D*2^-tagBits. -/
theorem actual_bit_tag_probability_le [Fintype Seed] [Fintype Tape] [Nonempty Tape]
    {tagBits : Nat} (enc : Seed → Tape → Core) (dec : Core → Option Seed)
    (fallback : Word tagBits) (star : Seed) (branch : Bool)
    (first : Program Seed Tape Core (Word tagBits) (FirstResult State) q0 d0)
    (second : State → Ciphertext Core (Word tagBits) → Program Seed Tape Core (Word tagBits) Bool q1 d1) :
    (uniform (Seed → Bundle Tape (Word tagBits))).prob (fun full =>
      (monitorCCA enc dec (oracles full) star branch first second).2.hiddenTag = true) ≤
      ((d0+d1 : Nat) : ℝ) * ((2 : ℝ)^tagBits)⁻¹ := by
  have h := actual_tag_probability_le enc dec fallback star branch first second
  simpa [Word,div_eq_mul_inv] using h

/-- Word encryption and bit tags: both actual statistical terms are now
explicit. The source/native single-bit reliability supplies hbit separately. -/
theorem finite_word_cca_bound {Coin BitCore : Type*} [Fintype Coin] [Nonempty Coin]
    [DecidableEq BitCore] {ell tagBits : Nat}
    (enc : Bool → Coin → BitCore) (dec : BitCore → Option Bool)
    (fallback : Bundle (Fin ell → Coin) (Word tagBits)) (star : Word ell)
    (first : Program (Word ell) (Fin ell → Coin) (Fin ell → BitCore) (Word tagBits) (FirstResult State) q0 d0)
    (second : State → Ciphertext (Fin ell → BitCore) (Word tagBits) →
      Program (Word ell) (Fin ell → Coin) (Fin ell → BitCore) (Word tagBits) Bool q1 d1)
    (delta : ℝ) (hdelta : 0 ≤ delta)
    (hbit : ∀ bit, (uniform Coin).prob (fun tape => dec (enc bit tape) ≠ some bit) ≤ delta) :
    |(GameGap.realProbability (encryptWord enc) (decodeWord dec) star true first second -
      GameGap.realProbability (encryptWord enc) (decodeWord dec) star false first second)/2| ≤
      GameGap.hitProbability (encryptWord enc) star first second + ((q0+q1+1 : Nat) : ℝ)*ell*delta +
        ((d0+d1 : Nat) : ℝ) * ((2 : ℝ)^tagBits)⁻¹ := by
  have h := finite_cca_bound (encryptWord enc) (decodeWord dec) fallback star first second
    ((ell : ℝ)*delta) (by positivity) (HonestCorrectness.uniform_word_failure enc dec delta hbit)
  simpa [Word,div_eq_mul_inv,mul_assoc] using h

end NuSeal.NativeCCA.ActualTagBound
