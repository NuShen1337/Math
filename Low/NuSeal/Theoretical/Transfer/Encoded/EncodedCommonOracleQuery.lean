import Theoretical.Transfer.Encoded.EncodedCommonOracleSampleLaw
import Theoretical.Primitives.EncodedKEEncryption

/-! One real KE challenge followed by the same common oracle. The query index
is a fixed coordinate of the publicly unrolled extraction table, not a secret.
Only runtime statement/key bits and literal baseline/probe bits are routed into
the one challenge subgraph. H is outside this circuit and is never rerun. -/
set_option backward.isDefEq.respectTransparency false

namespace NuSeal.EncodedCommonOracle
open EncodedOracleDAG FiniteRealLaw
set_option maxHeartbeats 1000000
variable {σ : Signature} {L k w keyBits kappa Lw contextWidth tapeWidth : Nat}

abbrev queryInputs (keyBits kappa Lw contextWidth : Nat) :=
  extras keyBits (KE.knownCount kappa Lw) contextWidth

def encodeQueryInput (keys : Bits keyBits) (statement : Bits kappa) (context : Bits contextWidth) :
    Bits (queryInputs keyBits kappa Lw contextWidth) :=
  Fin.append keys (Fin.append (KE.queryKnownInput statement (Sum.inl false))
    (Fin.append (KE.queryKnownInput statement (Sum.inl true)) context))

/-- One literal false and one literal true are sufficient for all challenge
seed/guard/message/probe bits; all statement and key bits remain runtime input. -/
def queryPreparation (query : KE.Query Lw) :
    Circuit σ (queryInputs keyBits kappa Lw contextWidth) ((1+(keyBits+KE.knownCount kappa Lw))+1) where
  wires := (queryInputs keyBits kappa Lw contextWidth+1)+1
  program := .const (.const (.inputs _) false) true
  output :=
    let falseWire := (Fin.last (queryInputs keyBits kappa Lw contextWidth)).castSucc
    let trueWire := Fin.last (queryInputs keyBits kappa Lw contextWidth+1)
    let bitWire := fun b : Bool => if b then trueWire else falseWire
    let oldWire := fun i : Fin (queryInputs keyBits kappa Lw contextWidth) => i.castSucc.castSucc
    Fin.append
      (Fin.append (fun _ : Fin 1 => trueWire)
        (Fin.append (fun i : Fin keyBits => oldWire (i.castAdd _))
          (Fin.append
            (fun i : Fin kappa => oldWire
              (((i.castAdd (Lw+1)).castAdd (KE.knownCount kappa Lw+contextWidth)).natAdd keyBits))
            (Fin.cons (bitWire (match query with | .inl b => b | .inr _ => false))
              (fun i : Fin Lw => bitWire (match query with | .inl _ => false | .inr j => decide (i=j)))))))
      (fun _ : Fin 1 => trueWire)

theorem queryPreparation_eval (sem : Semantics σ) (query : KE.Query Lw)
    (keys : Bits keyBits) (statement : Bits kappa) (context : Bits contextWidth) :
    (queryPreparation (σ := σ) (contextWidth := contextWidth) (keyBits := keyBits) (kappa := kappa) query).eval sem
      (encodeQueryInput keys statement context) =
      pure (encryptionInput true keys (KE.queryKnownInput statement query)) := by
  apply eq_of_expect_eq
  intro test
  simp only [queryPreparation,Circuit.eval,Program.eval,expect_map,expect_pure]
  congr 1
  unfold encryptionInput
  conv_rhs => rw [← append_singleton]
  funext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · refine Fin.addCases (fun b => ?_) (fun b => ?_) a
    · simp []
    · refine Fin.addCases (fun c => ?_) (fun c => ?_) b
      · simp [encodeQueryInput]
      · refine Fin.addCases (fun d => ?_) (fun d => ?_) c
        · cases query <;> simp only [encodeQueryInput,KE.queryKnownInput,KE.knownInput,Fin.append_left,Fin.append_right,appendBit_old,Fin.addCases_left]
        · induction d using Fin.cases with
          | zero => cases query <;> simp [KE.queryKnownInput,KE.knownInput,apply_ite]
          | succ i => cases query <;> simp [KE.queryKnownInput,KE.knownInput,KE.unitProbe,apply_ite,eq_comm]
  · simp []

def queryController
    (M : NandArithmetic.Circuit
      (queryInputs keyBits kappa Lw contextWidth+(1+tapeWidth)) L)
    (enc : Circuit σ ((1+(keyBits+KE.knownCount kappa Lw))+1) w)
    (query : KE.Query Lw) :
    Circuit (signature σ L k w contextWidth tapeWidth) (queryInputs keyBits kappa Lw contextWidth) 1 :=
  (((queryPreparation (σ := signature σ L k w contextWidth tapeWidth) query).comp
      (enc.inl (backendSignature L k w contextWidth tapeWidth))).keepInput.comp
    (Circuit.select (Fin.append (fun i : Fin w => i.natAdd (queryInputs keyBits kappa Lw contextWidth))
      (fun i => i.castAdd w)))).comp (sampleCommonOracle M enc)

theorem queryController_eval (sem : Semantics σ)
    (decode : Bits contextWidth → (Fin L → Bits w) → FiniteRealLaw Bool)
    (M : NandArithmetic.Circuit (queryInputs keyBits kappa Lw contextWidth+(1+tapeWidth)) L)
    (enc : Circuit σ ((1+(keyBits+KE.knownCount kappa Lw))+1) w)
    (query : KE.Query Lw) (keys : Bits keyBits) (statement : Bits kappa) (context : Bits contextWidth) :
    (queryController M enc query).eval
      (sumSemantics sem (backendSemantics (k := k) (tapeWidth := tapeWidth) decode))
      (encodeQueryInput keys statement context) =
    (enc.eval sem (encryptionInput true keys (KE.queryKnownInput statement query))).bind (fun challenge =>
      (sampleCommonOracle M enc).eval
        (sumSemantics sem (backendSemantics (k := k) (tapeWidth := tapeWidth) decode))
        (encodeSampleInput challenge keys (KE.queryKnownInput statement (Sum.inl false))
          (KE.queryKnownInput statement (Sum.inl true)) context)) := by
  apply eq_of_expect_eq
  intro test
  simp only [queryController,Circuit.eval_comp,Circuit.eval_keepInput,queryPreparation_eval,
    Circuit.eval_select,Circuit.eval_inl,leftSemantics_sum,expect_bind,expect_map,expect_pure]
  apply expect_congr
  intro challenge
  have h : (Fin.append (encodeQueryInput keys statement context) challenge ∘
      Fin.append (fun i : Fin w => i.natAdd (queryInputs keyBits kappa Lw contextWidth))
        (fun i => i.castAdd w)) =
      encodeSampleInput challenge keys (KE.queryKnownInput statement (Sum.inl false))
        (KE.queryKnownInput statement (Sum.inl true)) context := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
      simp [encodeSampleInput,encodeQueryInput]
  rw [h]

end NuSeal.EncodedCommonOracle
