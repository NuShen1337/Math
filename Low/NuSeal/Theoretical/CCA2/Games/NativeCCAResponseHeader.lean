import Theoretical.CCA2.Implementation.NativeCCAOrientationCircuit
import Theoretical.CCA2.Games.NativeCCAConcreteCollector

set_option backward.isDefEq.respectTransparency false

/-! Total fixed-width header codec for the actual CPA response's private
challenge packet. Both tags and the masked message bit are independent.
-/
namespace NuSeal.NativeCCA.ResponseHeader
open EncodedOracleDAG FiniteRealLaw

abbrev Header (t : Nat) := Bits t × Bool × Bits t
abbrev width (t : Nat) := t+(1+t)
def encode {t : Nat} (h : Header t) : Bits (width t) := Fin.append h.1 (Fin.append (fun _ : Fin 1 => h.2.1) h.2.2)
def decode {t : Nat} (x : Bits (width t)) : Header t :=
  (fun i => x (i.castAdd (1+t)),x (((0 : Fin 1).castAdd t).natAdd t),fun i => x ((i.natAdd 1).natAdd t))

theorem decode_encode {t : Nat} (h : Header t) : decode (encode h) = h := by
  rcases h with ⟨j,b,k⟩
  simp [decode,encode]

theorem encode_decode {t : Nat} (x : Bits (width t)) : encode (decode x) = x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [decode,encode]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp [decode,encode,Fin.eq_zero k]
    · simp [decode,encode]

def equivalence (t : Nat) : Header t ≃ Bits (width t) := ⟨encode,decode,decode_encode,encode_decode⟩

theorem uniform_decode (t : Nat) : (uniform (Bits (width t))).map decode = uniform (Header t) :=
  uniform_map_equivalence (equivalence t).symm

theorem cipher_encode {ell c t : Nat} (core : Fin ell → Bits c) (h : Header t) :
    FrontendCodec.encodeCipher (ConcreteCollector.packet core h) = Fin.append (Circuit.flattenBundle core) (encode h) := rfl

end NuSeal.NativeCCA.ResponseHeader
