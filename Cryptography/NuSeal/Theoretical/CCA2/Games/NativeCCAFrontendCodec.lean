import Theoretical.CCA2.Implementation.NativeCCAFiveDomainCircuit

set_option backward.isDefEq.respectTransparency false

/-! Lossless conversion between the original word-core experiment and the
serialized core used by actual native oracle/decryption programs.
-/
namespace NuSeal.NativeCCA.FrontendCodec
open WordEncryption FiniteRealLaw

abbrev Cipher (ell c t : Nat) := Ciphertext (Fin ell → Bits c) (Bits t)

def flatCipher {ell c t : Nat} (cipher : Cipher ell c t) : TableLogic.Cipher (ell*c) t :=
  ⟨EncodedOracleDAG.Circuit.flattenBundle cipher.core,cipher.confirmation,cipher.masked,cipher.authentication⟩
def wordCipher {ell c t : Nat} (cipher : TableLogic.Cipher (ell*c) t) : Cipher ell c t :=
  ⟨(flatEquiv ell c).symm cipher.core,cipher.confirmation,cipher.masked,cipher.authentication⟩

theorem word_flat {ell c t : Nat} (cipher : Cipher ell c t) : wordCipher (flatCipher cipher) = cipher := by
  have h : (flatEquiv ell c).symm (EncodedOracleDAG.Circuit.flattenBundle cipher.core) = cipher.core :=
    (flatEquiv ell c).symm_apply_apply cipher.core
  simp only [wordCipher,flatCipher,h]

theorem flat_word {ell c t : Nat} (cipher : TableLogic.Cipher (ell*c) t) : flatCipher (wordCipher cipher) = cipher := by
  have h : EncodedOracleDAG.Circuit.flattenBundle ((flatEquiv ell c).symm cipher.core) = cipher.core :=
    (flatEquiv ell c).apply_symm_apply cipher.core
  simp only [wordCipher,flatCipher,h]

def encodeCipher {ell c t : Nat} (cipher : Cipher ell c t) : Bits (TableLogic.cipherWidth (ell*c) t) :=
  TableLogic.encodeCipher (flatCipher cipher)
def decodeCipher {ell c t : Nat} (raw : Bits (TableLogic.cipherWidth (ell*c) t)) : Cipher ell c t :=
  wordCipher (TableLogic.decodeCipher raw)

theorem decode_encode {ell c t : Nat} (cipher : Cipher ell c t) : decodeCipher (encodeCipher cipher) = cipher := by
  rw [decodeCipher,encodeCipher,TableLogic.decode_encode,word_flat]
theorem encode_decode {ell c t : Nat} (raw : Bits (TableLogic.cipherWidth (ell*c) t)) : encodeCipher (decodeCipher raw) = raw := by
  rw [encodeCipher,decodeCipher,flat_word,TableLogic.encode_decode]
theorem flat_injective {ell c t : Nat} : Function.Injective (@flatCipher ell c t) :=
  Function.LeftInverse.injective word_flat

def flatOracles {ell r t : Nat} (o : Oracles (Bits ell) (Fin ell → Bits r) (Bits t)) :
    Oracles (Bits ell) (Bits (ell*r)) (Bits t) :=
  ⟨fun seed => EncodedOracleDAG.Circuit.flattenBundle (o.coins seed),o.confirm,o.pad,o.auth⟩

def wordEncrypt {p c ell : Nat} (base : ClassicalOracleBackend.Primitive (p+1) c) (pub : Bits p)
    (seed : Bits ell) (tapes : Fin ell → Bits base.coins) : Fin ell → Bits c :=
  fun i => base.run (Fin.append pub (fun _ : Fin 1 => seed i)) (tapes i)

theorem matches_flat {ell r c t : Nat} (enc : Bits ell → (Fin ell → Bits r) → Fin ell → Bits c)
    (o : Oracles (Bits ell) (Fin ell → Bits r) (Bits t)) (cipher : Cipher ell c t) (seed : Bits ell) :
    matchesCipher (fun s tape => EncodedOracleDAG.Circuit.flattenBundle (enc s ((flatEquiv ell r).symm tape)))
      (flatOracles o) (flatCipher cipher) seed = matchesCipher enc o cipher seed := by
  have ht : (flatEquiv ell r).symm (EncodedOracleDAG.Circuit.flattenBundle (o.coins seed)) = o.coins seed :=
    (flatEquiv ell r).symm_apply_apply (o.coins seed)
  have he : EncodedOracleDAG.Circuit.flattenBundle (enc seed (o.coins seed)) =
      EncodedOracleDAG.Circuit.flattenBundle cipher.core ↔ enc seed (o.coins seed) = cipher.core :=
    (flatEquiv ell c).injective.eq_iff
  apply Bool.eq_iff_iff.mpr
  simp only [matchesCipher,flatOracles,flatCipher,ht,decide_eq_true_eq,he]

theorem table_flat {ell r c t : Nat} (enc : Bits ell → (Fin ell → Bits r) → Fin ell → Bits c)
    (o : Oracles (Bits ell) (Fin ell → Bits r) (Bits t)) (seeds : List (Bits ell)) (cipher : Cipher ell c t) :
    tableDecrypt (fun s tape => EncodedOracleDAG.Circuit.flattenBundle (enc s ((flatEquiv ell r).symm tape)))
      (flatOracles o) seeds (flatCipher cipher) = tableDecrypt enc o seeds cipher := by
  simp only [tableDecrypt]
  have hm : matchesCipher (fun s tape => EncodedOracleDAG.Circuit.flattenBundle (enc s ((flatEquiv ell r).symm tape)))
      (flatOracles o) (flatCipher cipher) = matchesCipher enc o cipher := by
    funext seed
    exact matches_flat enc o cipher seed
  rw [hm]
  rfl

theorem tableOracle_flat {ell r c t : Nat} (enc : Bits ell → (Fin ell → Bits r) → Fin ell → Bits c)
    (o : Oracles (Bits ell) (Fin ell → Bits r) (Bits t)) (seeds : List (Bits ell))
    (challenge : Option (Cipher ell c t)) (cipher : Cipher ell c t) :
    Interaction.tableOracle (fun s tape => EncodedOracleDAG.Circuit.flattenBundle (enc s ((flatEquiv ell r).symm tape)))
      (flatOracles o) (challenge.map flatCipher) seeds (flatCipher cipher) =
      Interaction.tableOracle enc o challenge seeds cipher := by
  cases challenge with
  | none => simp [Interaction.tableOracle,table_flat]
  | some ch =>
    have he : flatCipher ch = flatCipher cipher ↔ ch = cipher := flat_injective.eq_iff
    simp only [Interaction.tableOracle,Option.map_some,Option.some.injEq,he,table_flat]

end NuSeal.NativeCCA.FrontendCodec
