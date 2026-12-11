import Theoretical.Circuits.EncodedCommonOracleCircuit
import Theoretical.Circuits.OracleRoutingCircuitSemantics
import Theoretical.Probability.KernelOrientedSampler

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Exact complete law of the reconstructed physical conditional oracle. -/
namespace NuSeal.EncodedCommonOracle
open EncodedOracleDAG FiniteRealLaw
set_option maxHeartbeats 1000000
variable {σ : Signature} {L k w keyBits known contextWidth tapeWidth : Nat}

def encryptionInput (enabled : Bool) (keys : Bits keyBits) (knownInput : Bits known) :
    Bits ((1+(keyBits+known))+1) :=
  appendBit (Fin.append (fun _ : Fin 1 => true) (Fin.append keys knownInput)) enabled

theorem append_singleton {n : Nat} (x : Bits n) (b : Bool) :
    Fin.append x (fun _ : Fin 1 => b) = appendBit x b := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have h : Fin.last n = (0 : Fin 1).natAdd n := Fin.ext rfl
    rw [h,Fin.append_right]
    simpa only [← h] using (appendBit_new x b).symm
  · change Fin.append x (fun _ : Fin 1 => b) (j.castAdd 1) = _
    simp

theorem prepare_eval (i : Fin L) (c0 c1 : Bits L) (j : Fin (2^k)) (challenge : Bits w)
    (keys : Bits keyBits) (known0 known1 : Bits known) (context : Bits contextWidth) :
    (prepare L k w keyBits known contextWidth i).eval
      (encode c0 c1 (NandArithmetic.natWord k j.val) challenge keys known0 known1 context) =
      encryptionInput (decide (i.val ≠ j.val)) keys
        (if (if i.val < j.val then c1 i else c0 i) then known1 else known0) := by
  simp only [prepare,NandArithmetic.Circuit.eval_fanout,NandArithmetic.Circuit.eval_mapOutput,
    KESelectorCircuit.constants_eval,NandArithmetic.Circuit.eval_relabel,
    NandArithmetic.Circuit.eval_muxWords,NandArithmetic.Circuit.eval_select,
    encode_raw,encode_keys,encode_knownLeft,encode_knownRight]
  have he : (@OracleRoutingCircuit.fillerEnable L k w i).eval
      (OracleRoutingCircuit.encode c0 c1 (NandArithmetic.natWord k j.val) challenge (fun _ _ => false) false false) =
      fun _ : Fin 1 => decide (i.val ≠ j.val) := by
    funext t
    rw [show t = 0 from Subsingleton.elim _ _]
    exact OracleRoutingCircuit.fillerEnable_natWord c0 c1 challenge (fun _ _ => false) false false j i
  rw [he]
  rw [OracleRoutingCircuit.chosenMessage_natWord]
  rw [append_singleton]
  rfl

def insert (j : Fin (2^k)) (challenge : Bits w) (f : Fin L → Bits w) : Fin L → Bits w :=
  fun i => if i.val = j.val then challenge else f i

theorem routedInput_encode (c0 c1 : Bits L) (menu : Bits k) (challenge : Bits w)
    (keys : Bits keyBits) (known0 known1 : Bits known) (context : Bits contextWidth) (f : Fin L → Bits w) :
    Fin.append (encode c0 c1 menu challenge keys known0 known1 context) (Circuit.flattenBundle f) ∘
      routedInput L k w keyBits known contextWidth =
      OracleRoutingCircuit.encode c0 c1 menu challenge f false false := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · simp [routedInput,encode,rawSlot,OracleRoutingCircuit.leftSlot,OracleRoutingCircuit.encode,OracleRoutingCircuit.unflatRow,OracleRoutingCircuit.unflatBit]
  · refine Fin.addCases (fun b => ?_) (fun b => ?_) a
    · simp [routedInput,encode,rawSlot,OracleRoutingCircuit.rightSlot,OracleRoutingCircuit.encode,OracleRoutingCircuit.unflatRow,OracleRoutingCircuit.unflatBit]
    · refine Fin.addCases (fun c => ?_) (fun c => ?_) b
      · simp [routedInput,encode,rawSlot,OracleRoutingCircuit.menuSlot,OracleRoutingCircuit.encode,OracleRoutingCircuit.unflatRow,OracleRoutingCircuit.unflatBit]
      · refine Fin.addCases (fun d => ?_) (fun d => ?_) c
        · simp [routedInput,encode,rawSlot,OracleRoutingCircuit.challengeSlot,OracleRoutingCircuit.encode,OracleRoutingCircuit.unflatRow,OracleRoutingCircuit.unflatBit]
        · refine Fin.addCases (fun e => ?_) (fun e => ?_) d
          · simp [routedInput,Circuit.flattenBundle,OracleRoutingCircuit.encode,OracleRoutingCircuit.unflatRow,OracleRoutingCircuit.unflatBit,Fin.divNat,Fin.modNat]
          · simp [routedInput,encode,rawSlot,OracleRoutingCircuit.outcomeSlot,OracleRoutingCircuit.encode,OracleRoutingCircuit.unflatRow,OracleRoutingCircuit.unflatBit]

theorem orientedInput_encode (c0 c1 : Bits L) (menu : Bits k) (challenge : Bits w)
    (keys : Bits keyBits) (known0 known1 : Bits known) (context : Bits contextWidth)
    (f : Fin L → Bits w) (decoded fair : Bool) :
    Fin.append (Fin.append (encode c0 c1 menu challenge keys known0 known1 context)
      (Circuit.flattenBundle f)) ![decoded,fair] ∘ orientedInput L k w keyBits known contextWidth =
      OracleRoutingCircuit.encode c0 c1 menu challenge f decoded fair := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · simp [orientedInput,routedInput,encode,rawSlot,OracleRoutingCircuit.leftSlot,OracleRoutingCircuit.encode,OracleRoutingCircuit.unflatRow,OracleRoutingCircuit.unflatBit]
  · refine Fin.addCases (fun b => ?_) (fun b => ?_) a
    · simp [orientedInput,routedInput,encode,rawSlot,OracleRoutingCircuit.rightSlot,OracleRoutingCircuit.encode,OracleRoutingCircuit.unflatRow,OracleRoutingCircuit.unflatBit]
    · refine Fin.addCases (fun c => ?_) (fun c => ?_) b
      · simp [orientedInput,routedInput,encode,rawSlot,OracleRoutingCircuit.menuSlot,OracleRoutingCircuit.encode,OracleRoutingCircuit.unflatRow,OracleRoutingCircuit.unflatBit]
      · refine Fin.addCases (fun d => ?_) (fun d => ?_) c
        · simp [orientedInput,routedInput,encode,rawSlot,OracleRoutingCircuit.challengeSlot,OracleRoutingCircuit.encode,OracleRoutingCircuit.unflatRow,OracleRoutingCircuit.unflatBit]
        · refine Fin.addCases (fun e => ?_) (fun e => ?_) d
          · simp [orientedInput,routedInput,Circuit.flattenBundle,OracleRoutingCircuit.fillerFlatSlot,
              OracleRoutingCircuit.encode,OracleRoutingCircuit.unflatRow,OracleRoutingCircuit.unflatBit,Fin.divNat,Fin.modNat]
          · fin_cases e <;> simp [orientedInput,OracleRoutingCircuit.encode]

theorem ciphertexts_eval (sem : Semantics (signature σ L k w contextWidth tapeWidth))
    (c0 c1 : Bits L) (j : Fin (2^k)) (challenge : Bits w)
    (keys : Bits keyBits) (known0 known1 : Bits known) (context : Bits contextWidth) (f : Fin L → Bits w) :
    ciphertexts.eval sem (Fin.append
      (encode c0 c1 (NandArithmetic.natWord k j.val) challenge keys known0 known1 context)
      (Circuit.flattenBundle f)) = pure (Circuit.flattenBundle (insert j challenge f)) := by
  rw [ciphertexts,Circuit.eval_ofNand,NandArithmetic.Circuit.eval_relabel,routedInput_encode]
  congr 1
  funext t
  obtain ⟨⟨i,b⟩,rfl⟩ := finProdFinEquiv.surjective t
  rw [Circuit.flattenBundle_apply]
  have hf : OracleRoutingCircuit.flat i b = finProdFinEquiv (i,b) := by
    apply Fin.ext
    simp [OracleRoutingCircuit.flat,finProdFinEquiv,Nat.add_comm,Nat.mul_comm]
  rw [← hf,OracleRoutingCircuit.ciphertextVector_natWord]
  by_cases h : i.val = j.val <;> simp [insert,h]

theorem freshDecode_eval (sem : Semantics σ)
    (decode : Bits contextWidth → (Fin L → Bits w) → FiniteRealLaw Bool)
    (c0 c1 : Bits L) (j : Fin (2^k)) (challenge : Bits w)
    (keys : Bits keyBits) (known0 known1 : Bits known) (context : Bits contextWidth) (f : Fin L → Bits w) :
    freshDecode.eval (sumSemantics sem (backendSemantics (k := k) (tapeWidth := tapeWidth) decode))
      (Fin.append (encode c0 c1 (NandArithmetic.natWord k j.val) challenge keys known0 known1 context)
        (Circuit.flattenBundle f)) = (decode context (insert j challenge f)).map (fun b _ => b) := by
  apply eq_of_expect_eq
  intro test
  simp only [freshDecode,Circuit.eval_comp,Circuit.eval_fanout,Circuit.eval_select,
    ciphertexts_eval,Circuit.eval_oracle,expect_bind,expect_map,expect_pure]
  have hc : (Fin.append (encode c0 c1 (NandArithmetic.natWord k j.val) challenge keys known0 known1 context)
      (Circuit.flattenBundle f) ∘ (fun i : Fin contextWidth => (contextSlot L k w keyBits known contextWidth i).castAdd (L*w))) =
      context := by funext i; simp [encode,contextSlot]
  rw [hc]
  change ((decode _ _).map (fun b _ => b)).expect test = _
  have h1 : (fun i : Fin contextWidth =>
      Fin.append context (Circuit.flattenBundle (insert j challenge f)) (i.castAdd (L*w))) = context := by
    funext i; simp
  have h2 : (fun i : Fin L => fun t : Fin w =>
      Fin.append context (Circuit.flattenBundle (insert j challenge f))
        ((finProdFinEquiv (i,t)).natAdd contextWidth)) = insert j challenge f := by
    funext i t; simp [Circuit.flattenBundle]
  rw [h1,h2,expect_map]

theorem decodeAndFair_eval (sem : Semantics σ)
    (decode : Bits contextWidth → (Fin L → Bits w) → FiniteRealLaw Bool)
    (c0 c1 : Bits L) (j : Fin (2^k)) (challenge : Bits w)
    (keys : Bits keyBits) (known0 known1 : Bits known) (context : Bits contextWidth) (f : Fin L → Bits w) :
    decodeAndFair.eval (sumSemantics sem (backendSemantics (k := k) (tapeWidth := tapeWidth) decode))
      (Fin.append (encode c0 c1 (NandArithmetic.natWord k j.val) challenge keys known0 known1 context)
        (Circuit.flattenBundle f)) = (decode context (insert j challenge f)).bind (fun d =>
          (uniform Bool).map (fun r => ![d,r])) := by
  apply eq_of_expect_eq
  intro test
  simp only [decodeAndFair,Circuit.eval_fanout,freshDecode_eval,callAlways_eval,expect_bind,expect_map]
  apply expect_congr
  intro d
  change ((uniform Bool).map (fun b => fun _ : Fin 1 => b)).expect _ = _
  rw [expect_map]
  apply expect_congr
  intro r
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Full law: sampled failure branches are never conditioned away. -/
theorem conditionalController_eval (sem : Semantics σ)
    (decode : Bits contextWidth → (Fin L → Bits w) → FiniteRealLaw Bool)
    (enc : Circuit σ ((1+(keyBits+known))+1) w)
    (c0 c1 : Bits L) (j : Fin (2^k)) (challenge : Bits w)
    (keys : Bits keyBits) (known0 known1 : Bits known) (context : Bits contextWidth) :
    let fullSem := sumSemantics sem (backendSemantics (k := k) (tapeWidth := tapeWidth) decode)
    let x := encode c0 c1 (NandArithmetic.natWord k j.val) challenge keys known0 known1 context
    (conditionalController enc).eval fullSem x =
      (independent (fun i => (filler enc i).eval fullSem x)).bind (fun f =>
        (decode context (insert j challenge f)).bind (fun d => (uniform Bool).map (fun r =>
          fun _ : Fin 1 => OrientedSampler.Experiment.orient
            (OrientedSampler.Experiment.slotBit c0 j) (OrientedSampler.Experiment.slotBit c1 j) d r))) := by
  dsimp only
  apply eq_of_expect_eq
  intro test
  simp only [conditionalController,Circuit.eval_comp,Circuit.eval_keepInput,fillers,
    Circuit.eval_bundleCount,expect_bind,expect_map,decodeAndFair_eval,Circuit.eval_ofNand,expect_pure]
  apply expect_congr
  intro f
  apply expect_congr
  intro d
  apply expect_congr
  intro r
  congr 1
  rw [NandArithmetic.Circuit.eval_relabel,orientedInput_encode]
  funext t
  rw [show t = 0 from Subsingleton.elim _ _]
  exact OracleRoutingCircuit.orientedOutput_natWord c0 c1 challenge f d r j


end NuSeal.EncodedCommonOracle
