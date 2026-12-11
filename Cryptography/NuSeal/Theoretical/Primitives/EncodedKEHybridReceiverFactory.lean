import Theoretical.Transfer.Encoded.EncodedCommonOracleCore
import Theoretical.Primitives.EncodedKEHybridLiteral
import Theoretical.Primitives.EncodedKEHybridReceiverLaw
import Theoretical.Primitives.EncodedKEHybridReceiverResources

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! A physical sampler and receiver-hybrid factory. The continuation is an
actual oracle DAG, so its sites remain in the program and are charged. -/
namespace NuSeal.EncodedKEHybridReceiver
open NandArithmetic GarblingCircuit FiniteRealLaw

abbrev signature (a r k fg cg keyWidth codeWidth responseWidth : Nat) :=
  EncodedKEEncryption.signature (freshLength a r) (descriptionLength a r k 2 fg cg)
    keyWidth codeWidth responseWidth

def initialCircuit {a r k fg cg keyWidth codeWidth responseWidth : Nat} (input : Bits a) :
    EncodedOracleDAG.Circuit (signature a r k fg cg keyWidth codeWidth responseWidth)
      k (inputLength a r k) :=
  (EncodedKEHybrid.literal k true).fanout ((EncodedOracleDAG.Circuit.select id).fanout
    ((EncodedKEHybrid.advice k input).fanout
      (EncodedCommonOracle.callAlways (σ := signature a r k fg cg keyWidth codeWidth responseWidth) .fairBits Fin.elim0)))

theorem initialCircuit_eval {a r k fg cg keyWidth codeWidth responseWidth : Nat}
    {RT ST : Type*} [Fintype ST] [Nonempty ST]
    (outer : TwoMessageOT RT ST (Bits keyWidth) (Bits responseWidth))
    (gcIO : Bits (descriptionLength a r k 2 fg cg) → FiniteRealLaw (Bits codeWidth))
    (input : Bits a) (challenge : Bits k) :
    (initialCircuit (fg := fg) (cg := cg) input).eval
      (EncodedKEEncryption.primitiveSemantics outer gcIO) challenge =
        (uniform (Bits (freshLength a r))).map (packInput challenge input) := by
  apply eq_of_expect_eq
  intro observe
  simp only [initialCircuit, EncodedOracleDAG.Circuit.eval_fanout,
    EncodedKEHybrid.literal_eval, EncodedKEHybrid.advice_eval,
    EncodedOracleDAG.Circuit.eval_select, EncodedCommonOracle.callAlways_eval,
    expect_bind, expect_map, expect_pure]
  rfl

def receiverFactory {a r k fg cg keyWidth codeWidth responseWidth outWidth : Nat}
    (f : Bounded (1+r) k fg) (c : OptionCircuit a cg) (j : Fin a) (input : Bits a)
    (next : EncodedOracleDAG.Circuit (signature a r k fg cg keyWidth codeWidth responseWidth)
      (descriptionLength a r k 2 fg cg+a*(1+r)) outWidth) :
    EncodedOracleDAG.Circuit (signature a r k fg cg keyWidth codeWidth responseWidth) k outWidth :=
  ((initialCircuit input).comp (EncodedOracleDAG.Circuit.ofNand (prepareCircuit f c j))).comp next

theorem receiverFactory_eval {a r k fg cg keyWidth codeWidth responseWidth outWidth : Nat}
    {RT ST : Type*} [Fintype ST] [Nonempty ST]
    (outer : TwoMessageOT RT ST (Bits keyWidth) (Bits responseWidth))
    (gcIO : Bits (descriptionLength a r k 2 fg cg) → FiniteRealLaw (Bits codeWidth))
    (f : Bounded (1+r) k fg) (c : OptionCircuit a cg) (j : Fin a) (input : Bits a)
    (next : EncodedOracleDAG.Circuit (signature a r k fg cg keyWidth codeWidth responseWidth)
      (descriptionLength a r k 2 fg cg+a*(1+r)) outWidth) (challenge : Bits k) :
    (receiverFactory f c j input next).eval (EncodedKEEncryption.primitiveSemantics outer gcIO) challenge =
      (uniform (Bits (freshLength a r))).bind (fun raw => next.eval
        (EncodedKEEncryption.primitiveSemantics outer gcIO)
        ((prepareCircuit f c j).eval (packInput challenge input raw))) := by
  simp only [receiverFactory, EncodedOracleDAG.Circuit.eval_comp, initialCircuit_eval,
    EncodedOracleDAG.Circuit.eval_ofNand]
  rw [FiniteRealLaw.bind_map, FiniteRealLaw.bind_assoc]
  simp only [FiniteRealLaw.pure_bind]

/-- An exact complete-test interface. The concrete gcIO/outer-sender circuit
is substituted for next; there is no semantic-operation node in this DAG. -/
theorem receiverFactory_exact {a r k fg cg keyWidth codeWidth responseWidth : Nat}
    {RT ST : Type*} [Fintype ST] [Nonempty ST]
    (outer : TwoMessageOT RT ST (Bits keyWidth) (Bits responseWidth))
    (gcIO : Bits (descriptionLength a r k 2 fg cg) → FiniteRealLaw (Bits codeWidth))
    (f : Bounded (1+r) k fg) (c : OptionCircuit a cg) (j : Fin a) (input : Bits a)
    (next : EncodedOracleDAG.Circuit (signature a r k fg cg keyWidth codeWidth responseWidth)
      (descriptionLength a r k 2 fg cg+a*(1+r)) 1)
    (test : Test (Garbling.View a (Bits r) (Bits codeWidth)))
    (hnext : ∀ descriptor labels,
      (next.eval (EncodedKEEncryption.primitiveSemantics outer gcIO)
        (Fin.append descriptor (EncodedKEEncryption.encodeKnownLabels labels))).map (fun bits => bits 0) =
        (gcIO descriptor).bind (fun code => test (code, labels)))
    (challenge : Bits k) :
    ((receiverFactory f c j input next).eval
      (EncodedKEEncryption.primitiveSemantics outer gcIO) challenge).map (fun bits => bits 0) =
      ProductHybrid.challengeTest (uniform (Bits r)) (Garbling.hiddenEncoder (first f) j.val) j
        (Garbling.receiverTest (first f) (fun p => gcIO (description (optionCode f p))) c input test) challenge := by
  rw [receiverFactory_eval, ← raw_receiverTest f c j input gcIO test challenge]
  apply eq_of_expect_eq
  intro observe
  simp only [expect_map, expect_bind]
  apply expect_congr
  intro raw
  rw [prepareCircuit_exact]
  simp only [readInput_packInput,readChallenge_packInput,readMask_packInput,readTape_packInput]
  have h := congrArg (fun law => law.expect observe) (hnext
    (description (optionCode f (.image c (EncodedKEEncryptionLaw.freshMask raw)
      (Garbling.embedImages (first f) input (fun i => EncodedKEEncryptionLaw.freshTapes raw i true)
        (Function.update (fun i => Garbling.hiddenEncoder (first f) j.val i
          (EncodedKEEncryptionLaw.freshTapes raw i false)) j challenge)))))
    (Garbling.selectedLabels (xorMask input (EncodedKEEncryptionLaw.freshMask raw))
      (fun i => EncodedKEEncryptionLaw.freshTapes raw i true)))
  simpa only [expect_map,expect_bind] using h

@[simp] theorem initialCircuit_constants {a r k fg cg keyWidth codeWidth responseWidth : Nat}
    (input : Bits a) :
    (initialCircuit (r := r) (k := k) (fg := fg) (cg := cg) (keyWidth := keyWidth)
      (codeWidth := codeWidth) (responseWidth := responseWidth) input).program.constants = a+2 := by
  simp [initialCircuit, EncodedKEHybrid.literal, EncodedCommonOracle.callAlways,
    EncodedOracleDAG.Circuit.oracle, EncodedOracleDAG.Circuit.select,
    EncodedOracleDAG.Program.constants]
  omega
@[simp] theorem initialCircuit_gates {a r k fg cg keyWidth codeWidth responseWidth : Nat}
    (input : Bits a) :
    (initialCircuit (r := r) (k := k) (fg := fg) (cg := cg) (keyWidth := keyWidth)
      (codeWidth := codeWidth) (responseWidth := responseWidth) input).program.gates = 0 := by
  simp [initialCircuit, EncodedKEHybrid.literal, EncodedCommonOracle.callAlways,
    EncodedOracleDAG.Circuit.oracle, EncodedOracleDAG.Circuit.select,EncodedOracleDAG.Program.gates]
@[simp] theorem initialCircuit_calls {a r k fg cg keyWidth codeWidth responseWidth : Nat}
    (input : Bits a) :
    (initialCircuit (r := r) (k := k) (fg := fg) (cg := cg) (keyWidth := keyWidth)
      (codeWidth := codeWidth) (responseWidth := responseWidth) input).program.calls = 1 := by
  simp [initialCircuit, EncodedKEHybrid.literal, EncodedCommonOracle.callAlways,
    EncodedOracleDAG.Circuit.oracle, EncodedOracleDAG.Circuit.select,EncodedOracleDAG.Program.calls]
@[simp] theorem initialCircuit_oracleCost {a r k fg cg keyWidth codeWidth responseWidth : Nat}
    (input : Bits a) (price : EncodedKEEncryption.Primitive → Nat) :
    (initialCircuit (r := r) (k := k) (fg := fg) (cg := cg) (keyWidth := keyWidth)
      (codeWidth := codeWidth) (responseWidth := responseWidth) input).program.oracleCost price = price .fairBits := by
  simp [initialCircuit, EncodedKEHybrid.literal, EncodedOracleDAG.Circuit.select,
    EncodedOracleDAG.Program.oracleCost]

@[simp] theorem receiverFactory_constants {a r k fg cg keyWidth codeWidth responseWidth outWidth : Nat}
    (f : Bounded (1+r) k fg) (c : OptionCircuit a cg) (j : Fin a) (input : Bits a)
    (next : EncodedOracleDAG.Circuit (signature a r k fg cg keyWidth codeWidth responseWidth)
      (descriptionLength a r k 2 fg cg+a*(1+r)) outWidth) :
    (receiverFactory f c j input next).program.constants = a+2+next.program.constants := by
  simp [receiverFactory,EncodedOracleDAG.Circuit.ofNand]

theorem receiverFactory_gates_le {a r k fg cg keyWidth codeWidth responseWidth outWidth : Nat}
    (f : Bounded (1+r) k fg) (c : OptionCircuit a cg) (j : Fin a) (input : Bits a)
    (next : EncodedOracleDAG.Circuit (signature a r k fg cg keyWidth codeWidth responseWidth)
      (descriptionLength a r k 2 fg cg+a*(1+r)) outWidth) :
    (receiverFactory f c j input next).program.gates ≤ preparationBound a r k fg cg+next.program.gates := by
  simp only [receiverFactory,EncodedOracleDAG.Circuit.gates_comp,initialCircuit_gates,
    EncodedOracleDAG.Circuit.ofNand,EncodedOracleDAG.Program.gates_ofNand,Nat.zero_add]
  exact Nat.add_le_add_right (prepareCircuit_gates_le f c j) _
@[simp] theorem receiverFactory_calls {a r k fg cg keyWidth codeWidth responseWidth outWidth : Nat}
    (f : Bounded (1+r) k fg) (c : OptionCircuit a cg) (j : Fin a) (input : Bits a)
    (next : EncodedOracleDAG.Circuit (signature a r k fg cg keyWidth codeWidth responseWidth)
      (descriptionLength a r k 2 fg cg+a*(1+r)) outWidth) :
    (receiverFactory f c j input next).program.calls = 1+next.program.calls := by
  simp [receiverFactory,EncodedOracleDAG.Circuit.ofNand]
@[simp] theorem receiverFactory_oracleCost {a r k fg cg keyWidth codeWidth responseWidth outWidth : Nat}
    (f : Bounded (1+r) k fg) (c : OptionCircuit a cg) (j : Fin a) (input : Bits a)
    (next : EncodedOracleDAG.Circuit (signature a r k fg cg keyWidth codeWidth responseWidth)
      (descriptionLength a r k 2 fg cg+a*(1+r)) outWidth) (price : EncodedKEEncryption.Primitive → Nat) :
    (receiverFactory f c j input next).program.oracleCost price = price .fairBits+next.program.oracleCost price := by
  simp [receiverFactory,EncodedOracleDAG.Circuit.ofNand]
end NuSeal.EncodedKEHybridReceiver
