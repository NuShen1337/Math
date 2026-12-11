import Theoretical.Machines.Core.EncodedRankVerifierModel
import Theoretical.Machines.Core.ThresholdEncoding
import Theoretical.Tiling.TilingVerifier

namespace NPOracle.ThresholdEncoding

theorem checkWitness_length {n : Nat} (k : Nat) (G : CertificateVerifier.Signs n)
    (out legal : Transcript n → Bool) (bits : List Bool) (h : checkWitness k G out legal bits = true) :
    bits.length ≤ n * 2 ^ n := by
  unfold checkWitness at h
  split at h
  · rename_i hsize
    rw [hsize.2, Nat.mul_comm n]
    exact Nat.mul_le_mul_right _ hsize.1
  · cases h

theorem checkWitness_iff {n : Nat} (k : Nat) (G : CertificateVerifier.Signs n)
    (out : Transcript n → Bool) (F : System n) (hF : Respects G.graph F) (legal : Transcript n → Bool)
    (hlegal : ∀ v, legal v = true ↔ Certified F v) :
    (∃ bits, checkWitness k G out legal bits = true) ↔ RankAtLeast G.graph out F k := by
  rw [← CertificateVerifier.executable_threshold G out F hF legal hlegal]
  constructor
  · rintro ⟨bits, h⟩
    unfold checkWitness at h
    split at h
    · exact ⟨readTable bits, h⟩
    · cases h
  · rintro ⟨v, hv⟩
    have hr := (CertificateVerifier.executable_threshold G out F hF legal hlegal).mp ⟨v, hv⟩
    have hk := rank_bound hF hr
    have hread : readTable (encodeTable v) = v := by
      funext i j
      have h := readTable_encode v i j []
      simpa using h
    refine ⟨encodeTable v, ?_⟩
    simp only [checkWitness, encodeTable_length, hk, and_self, reduceIte, hread, hv]

private theorem checkInstance_length (I : Instance) (bits : List Bool) (h : checkInstance I bits = true) :
    bits.length ≤ I.replyCount * 2 ^ I.replyCount := by
  unfold checkInstance at h
  split at h <;> rename_i hMode
  · simpa [Instance.replyCount, hMode] using checkWitness_length _ _ _ _ _ h
  · simpa [Instance.replyCount, hMode] using checkWitness_length _ _ _ _ _ h

theorem checkInstance_iff (I : Instance) : (∃ bits, checkInstance I bits = true) ↔ Accepts I := by
  let out : Transcript I.queries → Bool := fun v => I.formula.eval v
  by_cases h : I.lastBit = true
  · have hr : Respects (FinalOutput.extendSigns I.signs).graph (FinalOutput.actual out) := by
      rw [FinalOutput.extendSigns_graph]
      exact FinalOutput.actual_respects
    rw [Accepts, ite_eq_left h]
    simp only [checkInstance, ite_eq_left h]
    rw [checkWitness_iff I.threshold _ _ _ hr _ (FinalOutput.certifiedBit_correct out), FinalOutput.extendSigns_graph]
  · have hr : Respects I.signs.graph (topSystem I.queries) := fun _ _ _ _ _ => trivial
    have hlegal (v : Transcript I.queries) : true = true ↔ Certified (topSystem I.queries) v :=
      ⟨fun _ _ _ _ => trivial, fun _ => rfl⟩
    simp only [checkInstance, Accepts, ite_eq_right h]
    exact checkWitness_iff I.threshold _ out _ hr _ hlegal

private theorem readInstance_width {bits : List Bool} {I : Instance} (h : readInstance bits = some I) :
    I.replyCount ≤ bits.length := by
  cases bits with
  | nil => cases h
  | cons lastBit bits =>
    cases hu : readUnary bits with
    | none => simp [readInstance, hu] at h
    | some p =>
      obtain ⟨n, rest⟩ := p
      have hlen := readUnary_length hu
      let tail := rest.drop (2 * (n * n))
      by_cases hn : 2 * (n * n) ≤ rest.length
      · simp only [readInstance, hu, bind, Option.bind_some, ite_eq_left hn] at h
        change (readFormula n tail.length tail).bind _ = some I at h
        cases hf : readFormula n tail.length tail with
        | none => rw [hf] at h; cases h
        | some p =>
          obtain ⟨f, k⟩ := p
          rw [hf, Option.bind_some, Option.pure_def, Option.some.injEq] at h
          subst I
          simp only [Instance.replyCount, List.length_cons, hlen]
          split <;> omega
      · simp [readInstance, hu, hn] at h

/-- The wire language has a complete Boolean verifier with explicit
exponential witness length in the length of the input bit string. -/
theorem checkEncoding_iff (input : List Bool) :
    (∃ witness, witness.length ≤ input.length * 2 ^ input.length ∧ checkEncoding input witness = true) ↔
      Language input := by
  cases hi : readInstance input with
  | none => simp [Language, checkEncoding, hi]
  | some I =>
    simp only [checkEncoding, hi]
    constructor
    · rintro ⟨bits, _, hb⟩
      exact ⟨I, hi, (checkInstance_iff I).mp ⟨bits, hb⟩⟩
    · rintro ⟨J, hJ, h⟩
      rw [hi, Option.some.injEq] at hJ
      subst J
      obtain ⟨bits, hb⟩ := (checkInstance_iff I).mpr h
      have hl := readInstance_width hi
      have hpow := Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide) hl
      exact ⟨bits, (checkInstance_length I bits hb).trans (Nat.mul_le_mul hl hpow), hb⟩

end NPOracle.ThresholdEncoding
