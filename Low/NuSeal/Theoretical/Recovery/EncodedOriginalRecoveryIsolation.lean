import Theoretical.Source.SourceProgramSerializationSourceInput
import Theoretical.Transfer.Encoded.EncodedCommonOracleSampleMenu
import Theoretical.Transfer.CryptographicKernels

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# Exact fair-bit encoding of the complete original isolation experiment

Every matrix entry, every affine offset, the entire binary menu, and every
mask bit occurs once. The order is exactly the suffix expected by the ordinary
source-description generator. The menu has a power-of-two size, so decoding
uses every word with no rejection, modulo bias, or ideal finite sampler.
-/
namespace NuSeal.EncodedOriginalRecoveryIsolation
open NandArithmetic SourceEncoding SourceProgramSerialization FiniteRealLaw

abbrev Bits (n : Nat) := Fin n → Bool

/-- Full affine matrix, full offsets, binary menu, then independent mask. -/
def tapeWidth (ell : Nat) : Nat :=
  isolationMenuLength ell * ell +
    (isolationMenuLength ell + (compactSourceMenuWidth ell + ell))

def affineSlot (ell : Nat) (i : Fin (isolationMenuLength ell * ell)) :
    Fin (tapeWidth ell) := i.castAdd _

def offsetSlot (ell : Nat) (i : Fin (isolationMenuLength ell)) :
    Fin (tapeWidth ell) := (i.castAdd _).natAdd (isolationMenuLength ell * ell)

def menuSlot (ell : Nat) (i : Fin (compactSourceMenuWidth ell)) :
    Fin (tapeWidth ell) :=
  ((i.castAdd ell).natAdd (isolationMenuLength ell)).natAdd
    (isolationMenuLength ell * ell)

def maskSlot (ell : Nat) (i : Fin ell) : Fin (tapeWidth ell) :=
  ((i.natAdd (compactSourceMenuWidth ell)).natAdd (isolationMenuLength ell)).natAdd
    (isolationMenuLength ell * ell)

/-- The existing source serialization suffix, field for field. -/
def encodeTape (ell : Nat) (sample : IsolationOutcome ell × BinaryWord ell) :
    Bits (tapeWidth ell) :=
  Fin.append (fun ji : Fin (isolationMenuLength ell * ell) =>
    bitToBool (sample.1.2.1 (finProdFinEquiv.symm ji).1 (finProdFinEquiv.symm ji).2))
    (Fin.append (fun j => bitToBool (sample.1.2.2 j))
      (Fin.append (natWord (compactSourceMenuWidth ell) sample.1.1.val)
        (fun i => bitToBool (sample.2 i))))

/-- A total ordinary-bit decoder; the binary menu fits the original menu exactly. -/
def decodeTape (ell : Nat) (bits : Bits (tapeWidth ell)) :
    IsolationOutcome ell × BinaryWord ell :=
  ((⟨wordValue (fun i => bits (menuSlot ell i)),
      by simpa only [compactSourceMenuWidth_pow] using
        wordValue_lt (fun i => bits (menuSlot ell i))⟩,
    (fun j i => boolToBit (bits (affineSlot ell (finProdFinEquiv (j,i)))),
     fun j => boolToBit (bits (offsetSlot ell j)))),
   fun i => boolToBit (bits (maskSlot ell i)))

@[simp] theorem decodeTape_encodeTape (ell : Nat)
    (sample : IsolationOutcome ell × BinaryWord ell) :
    decodeTape ell (encodeTape ell sample) = sample := by
  apply Prod.ext
  · apply Prod.ext
    · apply Fin.ext
      simp [decodeTape, encodeTape, menuSlot, wordValue_natWord]
    · apply Prod.ext
      · funext j i
        simpa only [decodeTape, encodeTape, affineSlot, Fin.append_left,
          boolToBit_bitToBool] using
          congrArg (fun p : Fin (isolationMenuLength ell) × Fin ell =>
            sample.1.2.1 p.1 p.2) (finProdFinEquiv.symm_apply_apply (j,i))
      · funext j
        simp [decodeTape, encodeTape, offsetSlot]
  · funext i
    simp [decodeTape, encodeTape, maskSlot]

@[simp] theorem encodeTape_decodeTape (ell : Nat) (bits : Bits (tapeWidth ell)) :
    encodeTape ell (decodeTape ell bits) = bits := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [encodeTape, decodeTape, affineSlot, Fin.append_left,
      bitToBool_boolToBit]
    change bits (affineSlot ell (finProdFinEquiv (finProdFinEquiv.symm j))) =
      bits (affineSlot ell j)
    rw [Equiv.apply_symm_apply]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp [encodeTape, decodeTape, offsetSlot]
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) k
      · simp only [encodeTape, Fin.append_right, Fin.append_left, decodeTape]
        exact congrFun (EncodedCommonOracle.natWord_wordValue
          (fun i => bits (menuSlot ell i))) m
      · simp [encodeTape, decodeTape, maskSlot]

/-- An explicit bijection with a fixed number of fair bits. -/
def tapeEquiv (ell : Nat) :
    Bits (tapeWidth ell) ≃ (IsolationOutcome ell × BinaryWord ell) where
  toFun := decodeTape ell
  invFun := encodeTape ell
  left_inv := encodeTape_decodeTape ell
  right_inv := decodeTape_encodeTape ell

/-- Exact law identity for all menu slots, all affine rows, and the full mask. -/
theorem tape_uniform (ell : Nat) :
    (uniform (Bits (tapeWidth ell))).map (decodeTape ell) =
      (isolationLaw ell).joint (fun _ => uniform (BinaryWord ell)) := by
  have hiso : isolationLaw ell = uniform (IsolationOutcome ell) := by
    exact uniform_prod.symm
  rw [hiso]
  exact (uniform_map_equiv (tapeEquiv ell)).trans uniform_prod

/-- Each coordinate is an independent fair Boolean; no finite-menu primitive is assumed. -/
theorem independent_fair_bits (ell : Nat) :
    (independent (fun _ : Fin (tapeWidth ell) => uniform Bool)).map (decodeTape ell) =
      (isolationLaw ell).joint (fun _ => uniform (BinaryWord ell)) := by
  rw [← uniform_pi]
  exact tape_uniform ell

/-- The dynamic source matrix is followed by the exact complete random tape. -/
theorem append_sourceMatrix_encodeTape {r t ell : Nat}
    (source : SourcePaddingCircuit.Instance r t)
    (sample : IsolationOutcome ell × BinaryWord ell) :
    Fin.append (fun ji : Fin (t*r) =>
      source (finProdFinEquiv.symm ji).1 (finProdFinEquiv.symm ji).2)
      (encodeTape ell sample) = compactSourceDataBits source sample.1 sample.2 := rfl

/-- Every raw tape therefore supplies a legal source generator input. -/
theorem append_sourceMatrix_rawTape {r t ell : Nat}
    (source : SourcePaddingCircuit.Instance r t) (bits : Bits (tapeWidth ell)) :
    Fin.append (fun ji : Fin (t*r) =>
      source (finProdFinEquiv.symm ji).1 (finProdFinEquiv.symm ji).2) bits =
      compactSourceDataBits source (decodeTape ell bits).1 (decodeTape ell bits).2 := by
  rw [← append_sourceMatrix_encodeTape source (decodeTape ell bits), encodeTape_decodeTape]

theorem tapeWidth_le (ell : Nat) :
    tapeWidth ell ≤ 2*(ell+1)*ell + 4*ell+3 := by
  simpa only [compactSourceDataLength, tapeWidth, Nat.zero_mul, Nat.zero_add] using
    compactSourceDataLength_le 0 0 ell

@[simp] theorem tapeWidth_zero : tapeWidth 0 = 1 := by
  simp [tapeWidth, compactSourceMenuWidth, isolationMenuLength, nextPowerOfTwo]

end NuSeal.EncodedOriginalRecoveryIsolation

#print axioms NuSeal.EncodedOriginalRecoveryIsolation.Bits
#print axioms NuSeal.EncodedOriginalRecoveryIsolation.tapeWidth
#print axioms NuSeal.EncodedOriginalRecoveryIsolation.affineSlot
#print axioms NuSeal.EncodedOriginalRecoveryIsolation.offsetSlot
#print axioms NuSeal.EncodedOriginalRecoveryIsolation.menuSlot
#print axioms NuSeal.EncodedOriginalRecoveryIsolation.maskSlot
#print axioms NuSeal.EncodedOriginalRecoveryIsolation.encodeTape
#print axioms NuSeal.EncodedOriginalRecoveryIsolation.decodeTape
#print axioms NuSeal.EncodedOriginalRecoveryIsolation.decodeTape_encodeTape
#print axioms NuSeal.EncodedOriginalRecoveryIsolation.encodeTape_decodeTape
#print axioms NuSeal.EncodedOriginalRecoveryIsolation.tapeEquiv
#print axioms NuSeal.EncodedOriginalRecoveryIsolation.tape_uniform
#print axioms NuSeal.EncodedOriginalRecoveryIsolation.independent_fair_bits
#print axioms NuSeal.EncodedOriginalRecoveryIsolation.append_sourceMatrix_encodeTape
#print axioms NuSeal.EncodedOriginalRecoveryIsolation.append_sourceMatrix_rawTape
#print axioms NuSeal.EncodedOriginalRecoveryIsolation.tapeWidth_le
#print axioms NuSeal.EncodedOriginalRecoveryIsolation.tapeWidth_zero
