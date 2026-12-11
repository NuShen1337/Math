import Theoretical.Primitives.EncodedKEEncryptionResources
import Theoretical.Circuits.GCProgramSerializationMachine
namespace NuSeal.EncodedKEEncryption
open NandArithmetic GarblingCircuit WrapperResources
section Family
variable (Lw known r k fg cg keyWidth codeWidth responseWidth : Nat → Nat)
  (hLw : PolynomiallyBounded Lw) (hknown : PolynomiallyBounded known)
  (hr : PolynomiallyBounded r) (hk : PolynomiallyBounded k)
  (hfg : PolynomiallyBounded fg) (hcg : PolynomiallyBounded cg)
  (hkey : PolynomiallyBounded keyWidth) (hcode : PolynomiallyBounded codeWidth)
  (hresponse : PolynomiallyBounded responseWidth)
include hLw hknown hr hk hfg hcg hkey in
theorem nandBound_polynomiallyBounded :
    PolynomiallyBounded (fun N => nandBound (Lw N) (known N) (r N) (k N) (fg N) (cg N) (keyWidth N)) := by
  have hs := GCProgramSerialization.serializationBound_polynomiallyBounded
    (fun N => Lw N+known N) r k fg cg (polynomiallyBounded_add hLw hknown) hr hk hfg hcg
  unfold nandBound calls KE.labelBits
  repeat' first | assumption | apply polynomiallyBounded_add | apply polynomiallyBounded_mul |
    exact polynomiallyBounded_const _
variable (f : ∀ N, Bounded (1+r N) (k N) (fg N)) (c : ∀ N, OptionCircuit (Lw N+known N) (cg N))
include hLw hknown hr hk hfg hcg hkey hcode hresponse in
theorem encryptionFamily_wire_envelope :
    ∃ bound : Monomial, ∀ N, (encryptionCircuit (keyWidth := keyWidth N)
      (codeWidth := codeWidth N) (responseWidth := responseWidth N) (f N) (c N)).wires ≤ bound.eval N := by
  have hn := nandBound_polynomiallyBounded Lw known r k fg cg keyWidth hLw hknown hr hk hfg hcg hkey
  have hb : PolynomiallyBounded (fun N => (publicLength (Lw N) (known N) (keyWidth N)+1)+
      nandBound (Lw N) (known N) (r N) (k N) (fg N) (cg N) (keyWidth N)+
        (freshLength (Lw N+known N) (r N)+codeWidth N+calls (Lw N) (r N)*responseWidth N)) := by
    unfold publicLength freshLength calls KE.labelBits
    repeat' first | assumption | apply polynomiallyBounded_add | apply polynomiallyBounded_mul |
      exact polynomiallyBounded_const _
  apply polynomiallyBounded_of_le hb
  intro N
  rw [encryptionCircuit_wires]
  have hg := encryptionCircuit_gates_le (keyWidth := keyWidth N)
    (codeWidth := codeWidth N) (responseWidth := responseWidth N) (f N) (c N)
  rw [encryptionCircuit_gates] at hg
  exact Nat.add_le_add_right (Nat.add_le_add_left hg _) _
end Family
end NuSeal.EncodedKEEncryption
