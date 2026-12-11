import Theoretical.Primitives.EncodedKEEncryptionLabels
namespace NuSeal.EncodedKEEncryption
open GarblingCircuit
def decodeCiphertext {Lw known r codeWidth responseWidth : Nat}
    (raw : Bits (ciphertextLength Lw known r codeWidth responseWidth)) :
    KE.Ciphertext Lw known r (Bits codeWidth) (Bits responseWidth) :=
  ((fun j => raw (j.castAdd (known*(1+r)+(Lw*KE.labelBits r)*responseWidth)),
    fun i => KE.decodeLabel (fun j =>
      raw (((finProdFinEquiv (i,j)).castAdd ((Lw*KE.labelBits r)*responseWidth)).natAdd codeWidth))),
    fun i j => raw (((finProdFinEquiv (i,j)).natAdd (known*(1+r))).natAdd codeWidth))
@[simp] theorem decode_encode_ciphertext {Lw known r codeWidth responseWidth : Nat}
    (ct : KE.Ciphertext Lw known r (Bits codeWidth) (Bits responseWidth)) : decodeCiphertext (encodeCiphertext ct) = ct := by
  rcases ct with ⟨⟨code,labels⟩,responses⟩
  apply Prod.ext
  · apply Prod.ext
    · funext j; simp [decodeCiphertext, encodeCiphertext]
    · funext i
      dsimp only [decodeCiphertext]
      have h : (fun j => encodeCiphertext ((code,labels),responses)
          (((finProdFinEquiv (i,j)).castAdd ((Lw*KE.labelBits r)*responseWidth)).natAdd codeWidth)) =
          KE.encodeLabel (labels i) := by
        funext j
        simp only [encodeCiphertext, Fin.append_right, Fin.append_left, encodeKnownLabels, Equiv.symm_apply_apply]
      exact (congrArg (KE.decodeLabel (rImg := r)) h).trans (KE.decode_encode_label _)
  · funext i j
    simp only [decodeCiphertext, encodeCiphertext, Fin.append_right, Equiv.symm_apply_apply]
@[simp] theorem encode_decode_ciphertext {Lw known r codeWidth responseWidth : Nat}
    (raw : Bits (ciphertextLength Lw known r codeWidth responseWidth)) : encodeCiphertext (decodeCiphertext raw) = raw := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [encodeCiphertext, decodeCiphertext]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective j
      simp only [encodeCiphertext, Fin.append_right, Fin.append_left, encodeKnownLabels,
        Equiv.symm_apply_apply, decodeCiphertext, KE.encode_decode_label]
      rfl
    · obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective j
      simp only [encodeCiphertext, decodeCiphertext, Fin.append_right, Equiv.symm_apply_apply]
def ciphertextEquiv (Lw known r codeWidth responseWidth : Nat) :
    KE.Ciphertext Lw known r (Bits codeWidth) (Bits responseWidth) ≃ Bits (ciphertextLength Lw known r codeWidth responseWidth) where
  toFun := encodeCiphertext
  invFun := decodeCiphertext
  left_inv := decode_encode_ciphertext
  right_inv := encode_decode_ciphertext
end NuSeal.EncodedKEEncryption
