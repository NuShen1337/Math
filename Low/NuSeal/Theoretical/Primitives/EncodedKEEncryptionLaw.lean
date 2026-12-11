import Theoretical.Primitives.KEConstruction
import Theoretical.Circuits.EncodedOracleDAG
import MathlibImports

/-!
# Reconstructed exact finite laws for bit-encoded KE encryption

One fixed fresh bit tape is split by explicit coordinates into a mask and the
full two-slot receiver-tape table. The split is a bijection. The outer sender
responses are independent only after fixing the complete garbling output.
No efficiency, sampler realization, or cryptographic premise is added here.
-/
namespace NuSeal.EncodedKEEncryptionLaw
open FiniteRealLaw EncodedOracleDAG

/-- Mask first, followed by input-major, slot-major, receiver-bit-major tapes. -/
def freshTapeLength (a r : Nat) : Nat := a + a * (2 * r)

def freshMask {a r : Nat} (raw : Bits (freshTapeLength a r)) : Bits a :=
  fun i => raw (i.castAdd (a * (2 * r)))

def freshTapes {a r : Nat} (raw : Bits (freshTapeLength a r)) :
    Garbling.Tapes a (KE.ImageTape r) :=
  fun i b j => raw ((finProdFinEquiv
    (i, finProdFinEquiv ((if b then (1 : Fin 2) else 0), j))).natAdd a)

/-- Explicit inverse encoder, including the zero-width cases. -/
def packFresh {a r : Nat} (mask : Bits a) (tapes : Garbling.Tapes a (KE.ImageTape r)) :
    Bits (freshTapeLength a r) :=
  Fin.append mask (fun k =>
    let ij := finProdFinEquiv.symm k
    let bj := finProdFinEquiv.symm ij.2
    tapes ij.1 (bj.1 == 1) bj.2)

@[simp] theorem freshMask_packFresh {a r : Nat} (mask : Bits a)
    (tapes : Garbling.Tapes a (KE.ImageTape r)) : freshMask (packFresh mask tapes) = mask := by
  funext i
  simp [freshMask, packFresh]

@[simp] theorem freshTapes_packFresh {a r : Nat} (mask : Bits a)
    (tapes : Garbling.Tapes a (KE.ImageTape r)) : freshTapes (packFresh mask tapes) = tapes := by
  funext i b j
  cases b <;>
    simp only [freshTapes, packFresh, Bool.false_eq_true, ↓reduceIte,
      Fin.append_right, Equiv.symm_apply_apply] <;> rfl

@[simp] theorem packFresh_split {a r : Nat} (raw : Bits (freshTapeLength a r)) :
    packFresh (freshMask raw) (freshTapes raw) = raw := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp [packFresh, freshMask]
  · obtain ⟨⟨row, bit⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨slot, bit⟩, rfl⟩ := finProdFinEquiv.surjective bit
    fin_cases slot <;>
      simp only [packFresh, Fin.append_right, Equiv.symm_apply_apply,
        freshTapes] <;> rfl

/-- All fresh bits are used exactly once; this is not a distributional premise. -/
def freshEquiv (a r : Nat) : Bits (freshTapeLength a r) ≃
    (Bits a × Garbling.Tapes a (KE.ImageTape r)) where
  toFun raw := (freshMask raw, freshTapes raw)
  invFun mt := packFresh mt.1 mt.2
  left_inv := packFresh_split
  right_inv mt := by rcases mt with ⟨mask,tapes⟩; simp

/-- Exact full law of the split raw tape. -/
theorem uniform_freshEquiv (a r : Nat) :
    (uniform (Bits (freshTapeLength a r))).map (freshEquiv a r) =
      (uniform (Bits a)).joint (fun _ => uniform (Garbling.Tapes a (KE.ImageTape r))) := by
  rw [uniform_map_equiv, uniform_prod]

theorem expect_fresh_split {a r : Nat}
    (test : Bits a → Garbling.Tapes a (KE.ImageTape r) → ℝ) :
    (uniform (Bits (freshTapeLength a r))).expect (fun raw =>
      test (freshMask raw) (freshTapes raw)) =
      (uniform (Bits a)).expect (fun mask =>
        (uniform (Garbling.Tapes a (KE.ImageTape r))).expect (test mask)) := by
  have h := congrArg (fun law => law.expect (fun mt => test mt.1 mt.2)) (uniform_freshEquiv a r)
  simpa only [expect_map, expect_joint, freshEquiv, Equiv.coe_fn_mk] using h

section Encryption
variable {Lw known rImg : Nat} {OuterRT OuterST OuterK Response ImageK Circuit Out Code : Type*}
  [Fintype OuterST] [Nonempty OuterST] [Fintype Response] [fintypeCode : Fintype Code]

/-- The independent outer call laws for one already fixed full garbling output. -/
noncomputable def senderResponsesLaw
    (outer : TwoMessageOT OuterRT OuterST OuterK Response) (keys : Fin Lw → OuterK)
    (output : Garbling.Output (Lw + known) (KE.ImageTape rImg) Code) :
    FiniteRealLaw (KE.Calls Lw rImg → Response) :=
  independent (fun i => outer.senderLaw (keys (KE.callCoordinates i).1)
    (KE.labelPayload output i))

omit fintypeCode in
theorem senderResponsesLaw_algorithm
    [Fintype Code]
    (outer : TwoMessageOT OuterRT OuterST OuterK Response) (keys : Fin Lw → OuterK)
    (output : Garbling.Output (Lw + known) (KE.ImageTape rImg) Code) :
    senderResponsesLaw outer keys output =
      ((uniform OuterST).iid (Lw * KE.labelBits rImg)).map (fun tapes i =>
        outer.send (keys (KE.callCoordinates i).1) (KE.labelPayload output i) (tapes i)) := by
  symm
  exact independent_map (fun _ : KE.Calls Lw rImg => uniform OuterST)
    (fun i => outer.send (keys (KE.callCoordinates i).1) (KE.labelPayload output i))

/-- Obfuscation is sampled first, then fresh independent outer sender responses.
The complete ciphertext retains the public selected labels and every response. -/
noncomputable def conditionalEncryptionLaw
    (outer : TwoMessageOT OuterRT OuterST OuterK Response)
    (first : Bool → KE.ImageTape rImg → ImageK)
    (obfuscate : Garbling.Program (Lw + known) (KE.ImageTape rImg) ImageK Circuit Out →
      FiniteRealLaw Code)
    (circuit : Circuit) (keys : Fin Lw → OuterK) (x : Bits known)
    (mask : Bits (Lw + known)) (tapes : Garbling.Tapes (Lw + known) (KE.ImageTape rImg)) :
    FiniteRealLaw (KE.Ciphertext Lw known rImg Code Response) :=
  (obfuscate (.image circuit mask (Garbling.honestImages first tapes))).bind (fun code =>
    let output := (code, Garbling.labelPairs mask tapes)
    (senderResponsesLaw outer keys output).map (fun responses => (KE.publicPart x output, responses)))

/-- Exact normalization against the original KE construction. -/
theorem encryptionLaw_mask_tapes
    (outer : TwoMessageOT OuterRT OuterST OuterK Response)
    (first : Bool → KE.ImageTape rImg → ImageK)
    (obfuscate : Garbling.Program (Lw + known) (KE.ImageTape rImg) ImageK Circuit Out →
      FiniteRealLaw Code)
    (circuit : Circuit) (keys : Fin Lw → OuterK) (x : Bits known) :
    (uniform (Bits (Lw + known))).bind (fun mask =>
      (uniform (Garbling.Tapes (Lw + known) (KE.ImageTape rImg))).bind (fun tapes =>
        conditionalEncryptionLaw outer first obfuscate circuit keys x mask tapes)) =
      KE.encryptionLaw outer first obfuscate circuit keys x := by
  rw [KE.encryptionLaw_algorithm]
  apply eq_of_expect_eq
  intro test
  simp only [conditionalEncryptionLaw, senderResponsesLaw_algorithm,
    Garbling.garbleLaw, expect_bind, expect_map, expect_joint, KE.encryptFromGarbling]

theorem encryptionLaw_rawTape
    (outer : TwoMessageOT OuterRT OuterST OuterK Response)
    (first : Bool → KE.ImageTape rImg → ImageK)
    (obfuscate : Garbling.Program (Lw + known) (KE.ImageTape rImg) ImageK Circuit Out →
      FiniteRealLaw Code)
    (circuit : Circuit) (keys : Fin Lw → OuterK) (x : Bits known) :
    (uniform (Bits (freshTapeLength (Lw + known) rImg))).bind (fun raw =>
      conditionalEncryptionLaw outer first obfuscate circuit keys x
        (freshMask raw) (freshTapes raw)) = KE.encryptionLaw outer first obfuscate circuit keys x := by
  rw [← encryptionLaw_mask_tapes outer first obfuscate circuit keys x]
  apply eq_of_expect_eq
  intro test
  simp only [expect_bind]
  exact expect_fresh_split (fun mask tapes =>
    (conditionalEncryptionLaw outer first obfuscate circuit keys x mask tapes).expect test)

end Encryption

/-- Every key, executable circuit, code, and response is a complete bit string.
No injectivity or correctness premise for an abstract encoding is needed. -/
theorem encryptionLaw_rawTape_bits
    {Lw known rImg outerRT outerST outerKey response imageKey circuitWidth codeWidth : Nat}
    {Out : Type*}
    (outer : TwoMessageOT (Bits outerRT) (Bits outerST) (Bits outerKey) (Bits response))
    (first : Bool → KE.ImageTape rImg → Bits imageKey)
    (obfuscate : Garbling.Program (Lw + known) (KE.ImageTape rImg)
      (Bits imageKey) (Bits circuitWidth) Out → FiniteRealLaw (Bits codeWidth))
    (circuit : Bits circuitWidth) (keys : Fin Lw → Bits outerKey) (x : Bits known) :
    (uniform (Bits (freshTapeLength (Lw + known) rImg))).bind (fun raw =>
      conditionalEncryptionLaw outer first obfuscate circuit keys x
        (freshMask raw) (freshTapes raw)) = KE.encryptionLaw outer first obfuscate circuit keys x :=
  encryptionLaw_rawTape outer first obfuscate circuit keys x

end NuSeal.EncodedKEEncryptionLaw
