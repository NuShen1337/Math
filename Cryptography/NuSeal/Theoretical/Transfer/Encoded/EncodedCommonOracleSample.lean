import Theoretical.Circuits.EncodedCommonOracleCircuit

/-! Raw-tape runtime sampling for the common oracle. Both payloads are actual
executions of the fixed NAND graph M. The external challenge is never wired
into either payload graph. -/
namespace NuSeal.EncodedCommonOracle
open EncodedOracleDAG FiniteRealLaw
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {σ : Signature} {L k w keyBits known contextWidth tapeWidth : Nat}

abbrev sampleInputs (w keyBits known contextWidth : Nat) :=
  w+extras keyBits known contextWidth

def encodeSampleInput (challenge : Bits w) (keys : Bits keyBits)
    (known0 known1 : Bits known) (context : Bits contextWidth) :
    Bits (sampleInputs w keyBits known contextWidth) :=
  Fin.append challenge (Fin.append keys (Fin.append known0 (Fin.append known1 context)))

/-- One literal message bit, with selectors for context and fresh raw tape only. -/
def payloadPreparation (b : Bool) : Circuit (signature σ L k w contextWidth tapeWidth)
    (sampleInputs w keyBits known contextWidth+tapeWidth)
    (extras keyBits known contextWidth+(1+tapeWidth)) where
  wires := (sampleInputs w keyBits known contextWidth+tapeWidth)+1
  program := .const (.inputs _) b
  output := Fin.append
    (fun i : Fin (extras keyBits known contextWidth) => ((i.natAdd w).castAdd tapeWidth).castSucc)
    (Fin.append (fun _ : Fin 1 => Fin.last _)
      (fun i : Fin tapeWidth => (i.natAdd (sampleInputs w keyBits known contextWidth)).castSucc))

/-- Each copy has its own raw random tape and then evaluates the actual M graph. -/
def samplePayload (M : NandArithmetic.Circuit
    (extras keyBits known contextWidth+(1+tapeWidth)) L) (b : Bool) :
    Circuit (signature σ L k w contextWidth tapeWidth) (sampleInputs w keyBits known contextWidth) L :=
  ((callAlways (σ := signature σ L k w contextWidth tapeWidth)
    (Sum.inr Backend.payloadTape) Fin.elim0).keepInput.comp
      (payloadPreparation b)).comp (Circuit.ofNand M)

noncomputable def samplePayloadLaw (M : NandArithmetic.Circuit
    (extras keyBits known contextWidth+(1+tapeWidth)) L)
    (context : Bits (extras keyBits known contextWidth)) (b : Bool) : FiniteRealLaw (Bits L) :=
  (uniform (Bits tapeWidth)).map (fun tape =>
    M.eval (Fin.append context (Fin.append (fun _ : Fin 1 => b) tape)))

/-- Two independent tape calls and one independent raw binary menu call. -/
def sampleRandomness (M : NandArithmetic.Circuit
    (extras keyBits known contextWidth+(1+tapeWidth)) L) :
    Circuit (signature σ L k w contextWidth tapeWidth)
      (sampleInputs w keyBits known contextWidth) ((L+L)+k) :=
  ((samplePayload M false).fanout (samplePayload M true)).fanout
    (callAlways (σ := signature σ L k w contextWidth tapeWidth) (Sum.inr Backend.menuTape) Fin.elim0)

/-- Ordinary wire selection into the conditional controller, with a literal
false supplying its unused filler/outcome placeholders. -/
def sampleEncoding : Circuit (signature σ L k w contextWidth tapeWidth)
    (sampleInputs w keyBits known contextWidth+((L+L)+k))
    (inputs L k w keyBits known contextWidth) where
  wires := (sampleInputs w keyBits known contextWidth+((L+L)+k))+1
  program := .const (.inputs _) false
  output := Fin.append
    (Fin.append (fun i : Fin L => (((i.castAdd L).castAdd k).natAdd
      (sampleInputs w keyBits known contextWidth)).castSucc)
    (Fin.append (fun i : Fin L => (((i.natAdd L).castAdd k).natAdd
      (sampleInputs w keyBits known contextWidth)).castSucc)
    (Fin.append (fun i : Fin k => ((i.natAdd (L+L)).natAdd
      (sampleInputs w keyBits known contextWidth)).castSucc)
    (Fin.append (fun i : Fin w => ((i.castAdd (extras keyBits known contextWidth)).castAdd
      ((L+L)+k)).castSucc)
    (Fin.append (fun _ : Fin (L*w) => Fin.last _) (fun _ : Fin 2 => Fin.last _))))))
    (fun i : Fin (extras keyBits known contextWidth) =>
      ((i.natAdd w).castAdd ((L+L)+k)).castSucc)

/-- Closed sampler wrapper around the physical conditional encryption circuit. -/
def sampleCommonOracle (M : NandArithmetic.Circuit
    (extras keyBits known contextWidth+(1+tapeWidth)) L)
    (enc : Circuit σ ((1+(keyBits+known))+1) w) :
    Circuit (signature σ L k w contextWidth tapeWidth) (sampleInputs w keyBits known contextWidth) 1 :=
  ((sampleRandomness M).keepInput.comp sampleEncoding).comp (conditionalController enc)

 theorem payloadPreparation_eval (sem : Semantics (signature σ L k w contextWidth tapeWidth))
    (b : Bool) (challenge : Bits w) (context : Bits (extras keyBits known contextWidth))
    (tape : Bits tapeWidth) :
    (payloadPreparation b).eval sem (Fin.append (Fin.append challenge context) tape) =
      pure (Fin.append context (Fin.append (fun _ : Fin 1 => b) tape)) := by
  simp only [payloadPreparation,Circuit.eval,Program.eval,law_map_pure]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left, Fin.append_right, appendBit_old]
  · refine Fin.addCases (fun q => ?_) (fun q => ?_) j <;> simp only [Fin.append_left, Fin.append_right, appendBit_old, appendBit_new]

 theorem samplePayload_eval (sem : Semantics σ)
    (decode : Bits contextWidth → (Fin L → Bits w) → FiniteRealLaw Bool)
    (M : NandArithmetic.Circuit (extras keyBits known contextWidth+(1+tapeWidth)) L)
    (b : Bool) (challenge : Bits w) (context : Bits (extras keyBits known contextWidth)) :
    (samplePayload M b).eval (sumSemantics sem (backendSemantics (k := k) decode))
      (Fin.append challenge context) = samplePayloadLaw M context b := by
  apply eq_of_expect_eq
  intro test
  simp only [samplePayload,Circuit.eval_comp,Circuit.eval_keepInput,callAlways_eval,
    expect_bind,expect_map,payloadPreparation_eval,expect_pure,Circuit.eval_ofNand]
  simp only [sumSemantics,backendSemantics,samplePayloadLaw,expect_map]
  rfl

/-- No external challenge bit can influence either payload execution. -/
theorem samplePayload_challenge_independent (sem : Semantics σ)
    (decode : Bits contextWidth → (Fin L → Bits w) → FiniteRealLaw Bool)
    (M : NandArithmetic.Circuit (extras keyBits known contextWidth+(1+tapeWidth)) L)
    (b : Bool) (challenge challenge' : Bits w)
    (context : Bits (extras keyBits known contextWidth)) :
    (samplePayload M b).eval (sumSemantics sem (backendSemantics (k := k) decode))
      (Fin.append challenge context) =
    (samplePayload M b).eval (sumSemantics sem (backendSemantics (k := k) decode))
      (Fin.append challenge' context) := by
  rw [samplePayload_eval,samplePayload_eval]

 theorem sampleEncoding_eval (sem : Semantics (signature σ L k w contextWidth tapeWidth))
    (challenge : Bits w) (keys : Bits keyBits) (known0 known1 : Bits known)
    (context : Bits contextWidth) (c0 c1 : Bits L) (menu : Bits k) :
    sampleEncoding.eval sem (Fin.append (encodeSampleInput challenge keys known0 known1 context)
      (Fin.append (Fin.append c0 c1) menu)) = pure (encode c0 c1 menu challenge keys known0 known1 context) := by
  simp only [sampleEncoding,Circuit.eval,Program.eval,law_map_pure]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun q => ?_) (fun q => ?_) j
    · simp only [encode,OracleRoutingCircuit.encode,encodeSampleInput,
      Fin.append_left,Fin.append_right,appendBit_old, ite_self]
    · refine Fin.addCases (fun q => ?_) (fun q => ?_) q
      · simp only [encode,OracleRoutingCircuit.encode,encodeSampleInput,
          Fin.append_left,Fin.append_right,appendBit_old]
      · refine Fin.addCases (fun q => ?_) (fun q => ?_) q
        · simp only [encode,OracleRoutingCircuit.encode,encodeSampleInput,
      Fin.append_left,Fin.append_right,appendBit_old, ite_self]
        · refine Fin.addCases (fun q => ?_) (fun q => ?_) q
          · simp only [encode,OracleRoutingCircuit.encode,encodeSampleInput,
      Fin.append_left,Fin.append_right,appendBit_old, ite_self]
          · refine Fin.addCases (fun q => ?_) (fun q => ?_) q <;>
              simp only [encode,OracleRoutingCircuit.encode,encodeSampleInput,
      Fin.append_left,Fin.append_right,appendBit_new, ite_self]
  · simp only [encode,OracleRoutingCircuit.encode,encodeSampleInput,
      Fin.append_left,Fin.append_right,appendBit_old, ite_self]

/-- Exact complete output law over both independent payload tapes and all menu
bits. No payload-success event, validity restriction, or rejection is applied. -/
theorem sampleCommonOracle_eval (sem : Semantics σ)
    (decode : Bits contextWidth → (Fin L → Bits w) → FiniteRealLaw Bool)
    (M : NandArithmetic.Circuit (extras keyBits known contextWidth+(1+tapeWidth)) L)
    (enc : Circuit σ ((1+(keyBits+known))+1) w)
    (challenge : Bits w) (keys : Bits keyBits) (known0 known1 : Bits known)
    (context : Bits contextWidth) :
    let fullSem := sumSemantics sem (backendSemantics (k := k) (tapeWidth := tapeWidth) decode)
    let fullContext := Fin.append keys (Fin.append known0 (Fin.append known1 context))
    (sampleCommonOracle M enc).eval fullSem (encodeSampleInput challenge keys known0 known1 context) =
      (samplePayloadLaw M fullContext false).bind (fun c0 =>
        (samplePayloadLaw M fullContext true).bind (fun c1 =>
          (uniform (Bits k)).bind (fun menu => (conditionalController enc).eval fullSem
            (encode c0 c1 menu challenge keys known0 known1 context)))) := by
  dsimp only
  apply eq_of_expect_eq
  intro test
  simp only [sampleCommonOracle,Circuit.eval_comp,Circuit.eval_keepInput,sampleRandomness,
    Circuit.eval_fanout,expect_bind,expect_map,callAlways_eval]
  simp only [encodeSampleInput,samplePayload_eval,sumSemantics,backendSemantics]
  apply expect_congr
  intro c0
  apply expect_congr
  intro c1
  apply expect_congr
  intro menu
  have he := sampleEncoding_eval (sumSemantics sem (backendSemantics (k := k) (tapeWidth := tapeWidth) decode))
    challenge keys known0 known1 context c0 c1 menu
  dsimp only [encodeSampleInput] at he
  rw [he,expect_pure]

/-- Sampling overhead charges two raw payload tapes and one raw menu, never an
opaque payload or encryption operation. -/
theorem sampleCommonOracle_oracleCost (M : NandArithmetic.Circuit
    (extras keyBits known contextWidth+(1+tapeWidth)) L)
    (enc : Circuit σ ((1+(keyBits+known))+1) w)
    (price : (signature σ L k w contextWidth tapeWidth).Op → Nat) :
    (sampleCommonOracle M enc).program.oracleCost price =
      2*price (Sum.inr Backend.payloadTape)+price (Sum.inr Backend.menuTape)+
      L*enc.program.oracleCost (price ∘ Sum.inl)+
      price (Sum.inr Backend.freshPrepEval)+price (Sum.inr Backend.fairBit) := by
  simp [sampleCommonOracle,sampleRandomness,samplePayload,payloadPreparation,sampleEncoding,
    Circuit.keepInput,Circuit.ofNand,Program.oracleCost,conditionalController_oracleCost]
  omega

/-- Exactly two physical M copies, with no sampler NAND overhead. -/
theorem sampleCommonOracle_gates (M : NandArithmetic.Circuit
    (extras keyBits known contextWidth+(1+tapeWidth)) L)
    (enc : Circuit σ ((1+(keyBits+known))+1) w) :
    (sampleCommonOracle (k := k) M enc).program.gates =
      2*M.gates+(conditionalController (L := L) (k := k) (contextWidth := contextWidth) (tapeWidth := tapeWidth) enc).program.gates := by
  simp [sampleCommonOracle,sampleRandomness,samplePayload,payloadPreparation,sampleEncoding,
    Circuit.keepInput,Circuit.ofNand,callAlways,Program.gates,NandArithmetic.Circuit.gates]
  omega

/-- Two payload tags, three sampler enable bits, and one placeholder bit. -/
theorem sampleCommonOracle_constants (M : NandArithmetic.Circuit
    (extras keyBits known contextWidth+(1+tapeWidth)) L)
    (enc : Circuit σ ((1+(keyBits+known))+1) w) :
    (sampleCommonOracle (k := k) M enc).program.constants =
      6+(conditionalController (L := L) (k := k) (contextWidth := contextWidth) (tapeWidth := tapeWidth) enc).program.constants := by
  simp [sampleCommonOracle,sampleRandomness,samplePayload,payloadPreparation,sampleEncoding,
    Circuit.keepInput,Circuit.ofNand,callAlways,Program.constants]

/-- Precisely three additional oracle sites; M contributes no opaque call. -/
theorem sampleCommonOracle_calls (M : NandArithmetic.Circuit
    (extras keyBits known contextWidth+(1+tapeWidth)) L)
    (enc : Circuit σ ((1+(keyBits+known))+1) w) :
    (sampleCommonOracle (k := k) M enc).program.calls =
      3+(conditionalController (L := L) (k := k) (contextWidth := contextWidth) (tapeWidth := tapeWidth) enc).program.calls := by
  simp [sampleCommonOracle,sampleRandomness,samplePayload,payloadPreparation,sampleEncoding,
    Circuit.keepInput,Circuit.ofNand,callAlways,Program.calls]

end NuSeal.EncodedCommonOracle
