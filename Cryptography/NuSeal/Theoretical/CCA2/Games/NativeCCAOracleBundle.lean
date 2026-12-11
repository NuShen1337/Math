import Theoretical.CCA2.Games.NativeCCAInteractionLazy
import Theoretical.CCA2.Games.NativeCCAWordEncryption

set_option backward.isDefEq.respectTransparency false

/-! Total serialization of one trusted G/J/H/T row. All four fields are
stored internally; a public query may expose only its requested projection.
-/
namespace NuSeal.NativeCCA.OracleBundle
open WordEncryption FiniteRealLaw

abbrev Bundle (g t : Nat) := InteractionLazy.Bundle (Bits g) (Bits t)
abbrev width (g t : Nat) := g+(t+(1+(t+t)))

def encode {g t : Nat} (b : Bundle g t) : Bits (width g t) :=
  Fin.append b.1 (Fin.append b.2.1 (Fin.append (fun _ : Fin 1 => b.2.2.1)
    (Fin.append (b.2.2.2 false) (b.2.2.2 true))))

def coinsIndex (g t : Nat) (i : Fin g) : Fin (width g t) := i.castAdd (t+(1+(t+t)))
def confirmIndex (g t : Nat) (i : Fin t) : Fin (width g t) := (i.castAdd (1+(t+t))).natAdd g
def padIndex (g t : Nat) : Fin (width g t) := (((0 : Fin 1).castAdd (t+t)).natAdd t).natAdd g
def authFalseIndex (g t : Nat) (i : Fin t) : Fin (width g t) := ((i.castAdd t).natAdd 1).natAdd t |>.natAdd g
def authTrueIndex (g t : Nat) (i : Fin t) : Fin (width g t) := ((i.natAdd t).natAdd 1).natAdd t |>.natAdd g

def decode {g t : Nat} (x : Bits (width g t)) : Bundle g t :=
  (x ∘ coinsIndex g t,x ∘ confirmIndex g t,x (padIndex g t),
    fun bit => if bit then x ∘ authTrueIndex g t else x ∘ authFalseIndex g t)

theorem decode_encode {g t : Nat} (b : Bundle g t) : decode (encode b) = b := by
  rcases b with ⟨coins,confirm,pad,auth⟩
  apply Prod.ext
  · funext i
    simp [decode,encode,coinsIndex,Function.comp_def]
  · apply Prod.ext
    · funext i
      simp [decode,encode,confirmIndex,Function.comp_def]
    · apply Prod.ext
      · simp [decode,encode,padIndex]
      · funext bit i
        cases bit
        · simp [decode,encode,authFalseIndex,Function.comp_def]
        · simp only [decode,encode,authTrueIndex,Function.comp_apply,↓reduceIte,Fin.append_right]

theorem encode_decode {g t : Nat} (x : Bits (width g t)) : encode (decode x) = x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [encode,decode,coinsIndex]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [encode,decode,confirmIndex]
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp [encode,decode,padIndex,Fin.eq_zero j]
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simp [encode,decode,authFalseIndex]
        · simp only [encode,decode,authTrueIndex,Function.comp_apply,↓reduceIte,Fin.append_right]

def equivalence (g t : Nat) : Bundle g t ≃ Bits (width g t) :=
  ⟨encode,decode,decode_encode,encode_decode⟩

theorem uniform_decode (g t : Nat) :
    (uniform (Bits (width g t))).map decode = uniform (Bundle g t) :=
  uniform_map_equivalence (equivalence g t).symm

@[simp] theorem encode_coins {g t : Nat} (b : Bundle g t) (i : Fin g) : encode b (coinsIndex g t i) = b.1 i := by
  simp [encode,coinsIndex]
@[simp] theorem encode_confirm {g t : Nat} (b : Bundle g t) (i : Fin t) : encode b (confirmIndex g t i) = b.2.1 i := by
  simp [encode,confirmIndex]
@[simp] theorem encode_pad {g t : Nat} (b : Bundle g t) : encode b (padIndex g t) = b.2.2.1 := by
  simp [encode,padIndex]
@[simp] theorem encode_authFalse {g t : Nat} (b : Bundle g t) (i : Fin t) : encode b (authFalseIndex g t i) = b.2.2.2 false i := by
  simp [encode,authFalseIndex]
@[simp] theorem encode_authTrue {g t : Nat} (b : Bundle g t) (i : Fin t) : encode b (authTrueIndex g t i) = b.2.2.2 true i := by
  simp only [encode,authTrueIndex,Fin.append_right]

end NuSeal.NativeCCA.OracleBundle
