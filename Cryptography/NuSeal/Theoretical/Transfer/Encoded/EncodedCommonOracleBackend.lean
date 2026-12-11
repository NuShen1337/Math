import Theoretical.Transfer.Encoded.EncodedCommonOracleCore
import Theoretical.Circuits.EncodedOracleDAGBundle

/-! # The fresh decoder boundary is exactly its raw bit-word kernel
This adapter only re-associates classical bit wires. It does not decode or
canonicalize a public key, ciphertext, or state, and imposes no realizability
claim on an arbitrary real kernel. A supplied legal raw primitive can use the
all-input equality below, including every malformed word. -/
namespace NuSeal.EncodedCommonOracle
open EncodedOracleDAG FiniteRealLaw

def decoderWord {contextWidth L w : Nat} (context : Bits contextWidth)
    (ciphertexts : Fin L → Bits w) : Bits (contextWidth+L*w) :=
  Fin.append context (Circuit.flattenBundle ciphertexts)

noncomputable def decodeFromFlat {contextWidth L w : Nat}
    (raw : Bits (contextWidth+L*w) → FiniteRealLaw Bool)
    (context : Bits contextWidth) (ciphertexts : Fin L → Bits w) : FiniteRealLaw Bool :=
  raw (decoderWord context ciphertexts)

theorem decoderWord_project {contextWidth L w : Nat} (x : Bits (contextWidth+L*w)) :
    decoderWord (fun i : Fin contextWidth => x (i.castAdd (L*w)))
      (fun i : Fin L => fun j : Fin w => x ((finProdFinEquiv (i,j)).natAdd contextWidth)) = x := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · simp [decoderWord]
  · simp only [decoderWord,Fin.append_right,Circuit.flattenBundle]
    have he : finProdFinEquiv (a.divNat,a.modNat) = a := finProdFinEquiv.apply_symm_apply a
    exact congrArg (fun i => x (i.natAdd contextWidth)) he

/-- The actual primitive input word is passed unchanged to the raw kernel.
This equality is pointwise on all bit strings, not only canonical P,d inputs. -/
theorem backendSemantics_decodeFromFlat {contextWidth L k w tapeWidth : Nat}
    (raw : Bits (contextWidth+L*w) → FiniteRealLaw Bool) (x : Bits (contextWidth+L*w)) :
    backendSemantics (k := k) (tapeWidth := tapeWidth) (decodeFromFlat raw) Backend.freshPrepEval x =
      (raw x).map (fun b _ => b) := by
  change (raw (decoderWord _ _)).map _ = _
  rw [decoderWord_project]

#print axioms decoderWord
#print axioms decodeFromFlat
#print axioms decoderWord_project
#print axioms backendSemantics_decodeFromFlat
end NuSeal.EncodedCommonOracle
