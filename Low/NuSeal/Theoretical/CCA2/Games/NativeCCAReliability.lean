import Theoretical.CCA2.Games.NativeCCAProbability
import Theoretical.Transfer.Encoded.EncodedOriginalNativeReliability

/-! Link the seed-vector correctness calculation to the actual old native
honest encryption law and decoder. The original KeyGen support is retained;
no independent local correctness premise replaces the native theorem.
-/
namespace NuSeal.NativeCCA
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open FiniteRealLaw
open scoped BigOperators

theorem independent_coordinate_probability {I C : Type*} [Fintype I] [DecidableEq I]
    [Fintype C] (laws : I → FiniteRealLaw C) (j : I) (P : C → Prop) :
    (independent laws).prob (fun cs => P (cs j)) = (laws j).prob P := by
  classical
  let events : I → C → Prop := fun i c => if i = j then P c else True
  have he : (fun cs : I → C => ∀ i, events i (cs i)) = (fun cs => P (cs j)) := by
    funext cs
    apply propext
    simp [events]
  rw [← he, prob_independent_all]
  have hx : ∀ i, (laws i).prob (events i) = if i = j then (laws j).prob P else 1 := by
    intro i
    by_cases hij : i = j
    · subst i; simp [events]
    · simp [events, hij, prob, indicator, expect, (laws i).total]
  simp_rw [hx]
  simp

theorem independent_word_failure {C : Type*} [Fintype C] {ell : Nat}
    (laws : Bool → FiniteRealLaw C) (dec : C → Option Bool) (s : Word ell)
    (delta : ℝ) (h : ∀ b, (laws b).prob (fun c => dec c ≠ some b) ≤ delta) :
    (independent (fun i => laws (s i))).prob (fun cs => decodeWord dec cs ≠ some s) ≤
      ell * delta := by
  let mu := independent (fun i => laws (s i))
  calc
    _ ≤ mu.prob (fun cs => ∃ i, dec (cs i) ≠ some (s i)) := by
      apply mu.prob_mono
      intro cs hfail
      exact decodeWord_failure_has_coordinate (fun _ c => c) dec s cs hfail
    _ ≤ _ := by
      have hh := union_bound_constant mu (fun i cs => dec (cs i) ≠ some (s i)) delta
        (fun i => (independent_coordinate_probability (fun j => laws (s j)) i
          (fun c => dec c ≠ some (s i))).le.trans (h (s i)))
      simpa only [Fintype.card_fin] using hh

theorem independent_decoded_word_failure {ell : Nat}
    (laws : Bool → FiniteRealLaw (Option Bool)) (s : Word ell)
    (delta : ℝ) (h : ∀ b, (laws b).prob (fun x => x ≠ some b) ≤ delta) :
    (independent (fun i => laws (s i))).prob (fun xs => ∃ i, xs i ≠ some (s i)) ≤
      ell * delta := by
  have hh := union_bound_constant (independent (fun i => laws (s i)))
    (fun i xs => xs i ≠ some (s i)) delta
    (fun i => (independent_coordinate_probability (fun j => laws (s j)) i
      (fun x => x ≠ some (s i))).le.trans (h (s i)))
  simpa only [Fintype.card_fin] using hh

open EncodedOracleDAG WrapperResources
open EncodedOriginalNativeIOBounds EncodedOriginalNativeRoles EncodedOriginalNativeEvaluator
open EncodedOriginalInstantiatedConfiguration EncodedOriginalNativeHonestData

noncomputable def nativeDecodedBitLaw
    {nativeCodeWidth : Nat → Nat}
    (obfuscate : ClassicalOracleBackend.Family
      (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
    (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
    (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)
    (N : Nat) (hN : 16 ≤ N) :
    let data := originalData obfuscate hObfuscate evaluator ot N hN
    OriginalAlgorithms.FullSample N hN data.graph (Bits (ot.receiverTape (otRole N))) →
      Bool → FiniteRealLaw (Option Bool) :=
  let data := originalData obfuscate hObfuscate evaluator ot N hN
  fun sample b =>
      (OriginalOuterCorrectness.encryptionLaw N hN data.graph (ot.ot (otRole N))
        (ot.image (otRole N)) (fun code => data.gcIO.law (GarblingCircuit.description code))
        (OriginalAlgorithms.publicProjection N hN data.graph (ot.ot (otRole N)).first sample)
        b).map (OriginalOuterCorrectness.honestDecrypt N hN data.graph
            (ot.ot (otRole N)) data.execute sample)

theorem native_word_reliability
    {nativeCodeWidth : Nat → Nat}
    (obfuscate : ClassicalOracleBackend.Family
      (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
    (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
    (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)
    (hPerfect : evaluator.Perfect) (N : Nat) (hN : 16 ≤ N) :
    let data := originalData obfuscate hObfuscate evaluator ot N hN
    ∀ sample : OriginalAlgorithms.FullSample N hN data.graph (Bits (ot.receiverTape (otRole N))),
    0 < (OriginalAlgorithms.fullKeyGen N hN data.graph
      (fun code => data.source.law code.serialize.bits)).weight sample →
    ∀ (ell : Nat) (s : Word ell),
    (independent (fun i => nativeDecodedBitLaw obfuscate hObfuscate evaluator ot N hN
      sample (s i))).prob (fun decoded => ∃ i, decoded i ≠ some (s i)) ≤
      (ell : ℝ) * ((2 : ℝ)^N)⁻¹ := by
  dsimp only
  intro sample hs ell s
  have hb : ∀ b, (nativeDecodedBitLaw obfuscate hObfuscate evaluator ot N hN sample b).prob
      (fun x => x ≠ some b) ≤ ((2 : ℝ)^N)⁻¹ := by
    intro b
    simpa only [nativeDecodedBitLaw, prob_map] using
      (EncodedOriginalNativeReliability.honestKey_error_lt
        obfuscate hObfuscate evaluator ot hPerfect N hN sample hs b).le
  exact independent_decoded_word_failure
    (nativeDecodedBitLaw obfuscate hObfuscate evaluator ot N hN sample) s _ hb

/-- Independent oracle entries, pushed through actual native encryption and
decryption. This establishes the all-seed bad-event bound for this full
finite law; no exponential table is executed by a reduction. -/
theorem native_all_seed_reliability
    {nativeCodeWidth : Nat → Nat}
    (obfuscate : ClassicalOracleBackend.Family
      (fun lam => 3*UniversalNand.descriptionBits (lam+1) (lam+3)) nativeCodeWidth)
    (hObfuscate : ClassicalOracleBackend.PolynomialFamily obfuscate)
    (evaluator : EvaluatorFamily (IOFamily.standard obfuscate hObfuscate)) (ot : OTFamily)
    (hPerfect : evaluator.Perfect) (N : Nat) (hN : 16 ≤ N) :
    let data := originalData obfuscate hObfuscate evaluator ot N hN
    ∀ sample : OriginalAlgorithms.FullSample N hN data.graph (Bits (ot.receiverTape (otRole N))),
    0 < (OriginalAlgorithms.fullKeyGen N hN data.graph
      (fun code => data.source.law code.serialize.bits)).weight sample →
    ∀ ell : Nat,
    (independent (fun s : Word ell => independent (fun i =>
      nativeDecodedBitLaw obfuscate hObfuscate evaluator ot N hN sample (s i)))).prob
      (fun decoded => ∃ s i, decoded s i ≠ some (s i)) ≤
      (2 : ℝ)^ell * ell * ((2 : ℝ)^N)⁻¹ := by
  dsimp only
  intro sample hs ell
  let laws := fun s : Word ell => independent (fun i =>
    nativeDecodedBitLaw obfuscate hObfuscate evaluator ot N hN sample (s i))
  have hb (s : Word ell) : (independent laws).prob
      (fun decoded => ∃ i, decoded s i ≠ some (s i)) ≤ (ell : ℝ)*((2 : ℝ)^N)⁻¹ := by
    rw [independent_coordinate_probability laws s (fun xs => ∃ i, xs i ≠ some (s i))]
    exact native_word_reliability obfuscate hObfuscate evaluator ot hPerfect N hN sample hs ell s
  exact all_seed_failure_bound (independent laws) _ _ hb

end NuSeal.NativeCCA


