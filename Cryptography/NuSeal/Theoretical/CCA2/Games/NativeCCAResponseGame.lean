import Theoretical.CCA2.Games.NativeCCAResponseAlignment
import Theoretical.CCA2.Games.NativeCCAGlobalReduction

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-! The finite CCA inequality now ends in the actual ciphertext-only NAND
attacker, not a supplied finite kernel. The full key sampling law is an
unchanged input and one coordinate is selected for its whole averaged game.
-/
namespace NuSeal.NativeCCA.ResponseGame
open EncodedOracleDAG ClassicalOracleBackend SamplingTwoStage FiniteRealLaw

variable {p c ell t a s : Nat} (base : Primitive (p+1) c)
  (source0 : First base ell t (p+a) s) (source1 : Second base ell t (p+a) s)

def first (pub : Bits p) (ctx : Bits a) := Frontend.first source0 (Fin.append pub ctx)
def second (pub : Bits p) (ctx : Bits a) := Frontend.second source1 (Fin.append pub ctx)

noncomputable def bitLaw (keys : FiniteRealLaw (Bits p)) (j : Fin ell) (branch : Bool) : FiniteRealLaw Bool :=
  keys.bind fun pub => (base.law (Fin.append pub (fun _ : Fin 1 => branch))).bind fun cipher =>
    ((ResponseCircuit.primitive base source0 source1 j).law (Fin.append pub cipher)).map (fun out => out (0 : Fin 1))

theorem bitLaw_fixed (keys : FiniteRealLaw (Bits p)) (j : Fin ell) (branch : Bool)
    (fallback : InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t)) :
    bitLaw base source0 source1 keys j branch =
      ListHybrid.fixedBitLaw keys (uniform (Bits base.coins)) (ResponseAlignment.bitEnc base)
        (ResponseAlignment.collect base source0 source1 fallback) j branch := by
  rw [ListHybrid.fixedBitLaw_external]
  unfold bitLaw
  apply eq_of_expect_eq
  intro test
  simp only [expect_bind]
  apply expect_congr
  intro pub
  have he : base.law (Fin.append pub (fun _ : Fin 1 => branch)) =
      (uniform (Bits base.coins)).map (ResponseAlignment.bitEnc base pub branch) := rfl
  rw [he,expect_map]
  conv_rhs => rw [expect_map]
  apply expect_congr
  intro tape
  exact congrArg (fun law => law.expect test)
    (ResponseAlignment.primitive_fixedResponse base source0 source1 fallback pub j (ResponseAlignment.bitEnc base pub branch tape))

theorem collect_eq (fallback : InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t)) :
    GlobalReduction.collect (uniform (Bits a)) (ResponseAlignment.bitEnc base) fallback
      (first base source0) (second base source1) = ResponseAlignment.collect base source0 source1 fallback := by
  rfl

/-- Complete finite reduction to a constructed native attacker. The sole
reliability input is the bit encryptor's supported-key correctness bound;
the CCA simulation, whole tape law, coordinate choice and attacker are derived.
-/
theorem cca_to_actual_bit {Key : Type*} [Fintype Key] [NeZero ell]
    (keys : FiniteRealLaw Key) (publicKey : Key → Bits p) (dec : Key → Bits c → Option Bool)
    (fallback : InteractionLazy.Bundle (Frontend.Tape base ell) (Bits t))
    (delta : ℝ) (hdelta : 0 ≤ delta)
    (hbit : ∀ key, 0 < keys.weight key → ∀ bit,
      (uniform (Bits base.coins)).prob (fun tape => dec key (ResponseAlignment.bitEnc base (publicKey key) bit tape) ≠ some bit) ≤ delta) :
    ∃ j : Fin ell,
    |(GlobalReduction.realMean keys (uniform (Bits a)) publicKey (ResponseAlignment.bitEnc base) dec
        (first base source0) (second base source1) true -
      GlobalReduction.realMean keys (uniform (Bits a)) publicKey (ResponseAlignment.bitEnc base) dec
        (first base source0) (second base source1) false)/2| ≤
      2*ell*|signedAdvantage (bitLaw base source0 source1 (keys.map publicKey) j false)
        (bitLaw base source0 source1 (keys.map publicKey) j true) id| +
      ((Frontend.publicCalls source0.program+Frontend.publicCalls source1.program : Nat) : ℝ)/(2:ℝ)^ell +
      ((Frontend.publicCalls source0.program+Frontend.publicCalls source1.program+1 : Nat) : ℝ)*ell*delta +
      ((Frontend.decryptCalls source0.program+Frontend.decryptCalls source1.program : Nat) : ℝ)*((2:ℝ)^t)⁻¹ := by
  obtain ⟨j,hj⟩ := GlobalReduction.global_finite_cca_to_bit keys (uniform (Bits a)) publicKey (ResponseAlignment.bitEnc base) dec
    fallback (first base source0) (second base source1) delta hdelta hbit
  refine ⟨j,?_⟩
  rw [bitLaw_fixed base source0 source1 _ j false fallback,bitLaw_fixed base source0 source1 _ j true fallback]
  simpa only [collect_eq] using hj

end NuSeal.NativeCCA.ResponseGame
