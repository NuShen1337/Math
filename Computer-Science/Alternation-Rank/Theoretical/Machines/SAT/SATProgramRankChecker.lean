import Theoretical.Machines.SAT.SATProgramRank
import Theoretical.Machines.SAT.SATQueryEnumeration
import Theoretical.Machines.Core.EncodedRankVerifier

namespace NPOracle.SATQueryCertificate.ProgramRank

open ThresholdEncoding

def localBit (G : Generator) (I : Instance) (i : Fin I.queries) (h : History i) : Bool :=
  decideWord (localWord G I i h)

def respectsBit (G : Generator) (I : Instance) : Bool :=
  (List.finRange I.queries).all fun i =>
    let histories := List.finRange (2^i.val)
    histories.all fun a => histories.all fun b =>
      let p := binaryTranscript i.val a.val
      let q := binaryTranscript i.val b.val
      CertificateVerifier.implies (CertificateVerifier.localTest I.signs i p q)
        (CertificateVerifier.implies (localBit G I i p) (localBit G I i q))

def certifiedBit (G : Generator) (I : Instance) (v : Transcript I.queries) : Bool :=
  (List.finRange I.queries).all fun i =>
    CertificateVerifier.implies (v i) (localBit G I i (history v i))

def checkInstance (G : Generator) (I : Instance) (witness : List Bool) : Bool :=
  if respectsBit G I then
    checkWitness I.threshold I.signs I.outputCircuit.eval (certifiedBit G I) witness
  else false

def checkEncoding (G : Generator) (raw witness : List Bool) : Bool :=
  match readInstance raw with
  | none => false
  | some I => checkInstance G I witness

@[simp] theorem localBit_correct (G : Generator) (I : Instance) (i : Fin I.queries) (h : History i) :
    localBit G I i h = true ↔ system G I i h :=
  decides_sat _

private theorem enumerate_histories (n : Nat) (p : Transcript n → Prop) :
    (∀ a : Fin (2^n), p (binaryTranscript n a.val)) ↔ ∀ a, p a := by
  constructor
  · intro every a
    let i : Fin (2^n) := ⟨binaryValue a,binary_bound a⟩
    have eq : binaryTranscript n i.val = a := by
      apply binaryValue_injective
      rw [binaryValue_encode,Nat.mod_eq_of_lt (binary_bound a)]
    exact eq ▸ every i
  · exact fun h i => h _

theorem respectsBit_correct (G : Generator) (I : Instance) :
    respectsBit G I = true ↔ Respects I.signs.graph (system G I) := by
  simp only [respectsBit,List.all_eq_true,List.mem_finRange,true_implies,Respects]
  refine forall_congr' fun i => ?_
  simp only [CertificateVerifier.implies_true,CertificateVerifier.local_correct,localBit_correct]
  let checked (p q : History i) := LocalLE I.signs.graph i p q → system G I i p → system G I i q
  have first := enumerate_histories i.val
    (fun p => ∀ b : Fin (2^i.val), checked p (binaryTranscript i.val b.val))
  exact first.trans (forall_congr' fun p => enumerate_histories i.val (checked p))

theorem certifiedBit_correct (G : Generator) (I : Instance) (v : Transcript I.queries) :
    certifiedBit G I v = true ↔ Certified (system G I) v := by
  simp only [certifiedBit,List.all_eq_true,List.mem_finRange,true_implies,
    CertificateVerifier.implies_true,localBit_correct,Certified,CertifiedBefore,Fin.isLt]

theorem checkInstance_correct (G : Generator) (I : Instance) :
    (∃ w, checkInstance G I w = true) ↔ Accepts G I := by
  by_cases respects : Respects I.signs.graph (system G I)
  · simp only [checkInstance,(respectsBit_correct G I).mpr respects,reduceIte,Accepts,respects,true_and]
    exact checkWitness_iff _ _ _ _ respects _ (certifiedBit_correct G I)
  · have no : respectsBit G I ≠ true := fun h => respects ((respectsBit_correct G I).mp h)
    simp [checkInstance,no,Accepts,respects]

/-- The raw program instance has the original compatible-chain semantics
under the executable verifier. Each local answer is obtained by exhaustive
SAT checking of the generated query. -/
theorem checkEncoding_correct (G : Generator) (raw : List Bool) :
    (∃ w, checkEncoding G raw w = true) ↔ Language G raw := by
  cases decoded : readInstance raw with
  | none => simp [checkEncoding,Language,decoded]
  | some I => simpa [checkEncoding,Language,decoded] using checkInstance_correct G I

end NPOracle.SATQueryCertificate.ProgramRank
