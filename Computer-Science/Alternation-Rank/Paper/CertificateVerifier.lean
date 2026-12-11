import Theoretical.Machines.Core.VerifierModel
import Paper.Alternation

namespace NPOracle

namespace CertificateVerifier

variable {n : Nat}

@[simp] theorem implies_true (a b : Bool) :
    implies a b = true ↔ (a = true → b = true) := by cases a <;> cases b <;> decide

theorem local_correct (G : Signs n) (i : Fin n) (p q : History i) :
    localTest G i p q = true ↔ LocalLE G.graph i p q := by
  simp [localTest, List.all_eq_true, LocalLE, Signs.graph]

theorem pair_correct (G : Signs n) (x y : Transcript n) :
    pairTest G x y = true ↔ Compatible G.graph x y := by
  simp [pairTest, List.all_eq_true, local_correct, Compatible]

private theorem xor_true (a b : Bool) : (Bool.xor a b = true) ↔ a ≠ b := by
  cases a <;> cases b <;> decide

theorem check_correct {k : Nat} (G : Signs n) (out : Transcript n → Bool) (legal : Transcript n → Bool)
    (v : Fin (k + 1) → Transcript n) :
    check G out legal v = true ↔
      v 0 = zeroTranscript n ∧ Alternates out v ∧ TranscriptChain G.graph v ∧
      (∀ i, legal (v i) = true) := by
  have hz : (∀ i, (!v 0 i) = true) ↔ v 0 = zeroTranscript n := by
    constructor
    · intro h
      funext i
      cases hi : v 0 i with
      | false => rfl
      | true => simpa [hi] using h i
    · intro h i
      simp [h, zeroTranscript]
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    implies_true, xor_true, decide_eq_true_eq, pair_correct, hz, Alternates, TranscriptChain]
  constructor
  · rintro ⟨⟨h₀, ha⟩, hc⟩
    exact ⟨h₀, ha, fun i => (hc i).2, fun i => (hc i).1⟩
  · rintro ⟨h₀, ha, hc, hv⟩
    exact ⟨⟨h₀, ha⟩, fun i => ⟨hv i, hc i⟩⟩

/-- The executable finite verifier accepts a certificate exactly when the
rank threshold holds, for any supplied exact certificate predicate. -/
theorem executable_threshold {k : Nat} (G : Signs n) (out : Transcript n → Bool) (F : System n)
    (hF : Respects G.graph F) (legal : Transcript n → Bool)
    (hl : ∀ v, legal v = true ↔ Certified F v) :
    (∃ v : Fin (k + 1) → Transcript n, check G out legal v = true) ↔ RankAtLeast G.graph out F k := by
  rw [rank_certificate _ _ _ hF]
  simp only [check_correct, hl]

end CertificateVerifier

end NPOracle
