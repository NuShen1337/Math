import Theoretical.Circuits.InnerMatrixKeyGenCircuit

/-! # Real Boolean TM2 key generation and the original exact fullKeyLaw -/
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace NuSeal.InnerMatrixKeyGenCircuit
open NandArithmetic CompilerCompCircuit InnerMatrixScheme Turing FiniteRealLaw
open InnerMatrixEncryptionCircuit
open scoped BigOperators

def aGateBound (c : Config) := 1+c.residueWidth*(48*(c.bq+1)+2)
def publicWordGateBound (c : Config) := aGateBound c+c.m*(affineGateBound c.bq+aGateBound c)

@[simp] theorem aWord_gates (c : Config) (i : Fin c.n) (j : Fin c.m) :
    (aWord c i j).gates = aGateBound c := by simp [aWord, aGateBound]
@[simp] theorem xWord_gates (c : Config) (j : Fin c.m) : (xWord c j).gates = 0 := rfl

theorem alWord_gates_le (c : Config) (i : Fin c.n) :
    (alWord c i).gates ≤ c.m*(affineGateBound c.bq+aGateBound c) := by
  have h := dotCircuit_gates_le (zeroWire c) (oneWire c) c.bq c.q
    (List.ofFn (fun j : Fin c.m => (aWord c i j, xWord c j))) (aGateBound c) (by
      intro p hp
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
      simp)
  simpa only [alWord, List.length_ofFn] using h

theorem publicWord_gates_le (c : Config) (f : PublicField c) :
    (publicWord c f).gates ≤ publicWordGateBound c := by
  rcases f with (ij | i) | (ij | i)
  · simp [publicWord, publicWordGateBound]
  · have h := alWord_gates_le c i
    change (alWord c i).gates ≤ _
    unfold publicWordGateBound
    omega
  · simp only [publicWord, gtWord, Circuit.gates_modWord, Circuit.gates_select, Nat.zero_add]
    have hr : c.bq ≤ c.residueWidth := by unfold Config.residueWidth; omega
    have h := Nat.mul_le_mul_right (48*(c.bq+1)+2) hr
    unfold publicWordGateBound aGateBound
    omega
  · simp only [publicWord, gtWord, Circuit.gates_modWord, Circuit.gates_select, Nat.zero_add]
    have hr : c.bq ≤ c.residueWidth := by unfold Config.residueWidth; omega
    have h := Nat.mul_le_mul_right (48*(c.bq+1)+2) hr
    unfold publicWordGateBound aGateBound
    omega

def gateBound (c : Config) := FixedWeightCircuit.gateBudget c.rankWidth c.m+3+
  outputLength c*publicWordGateBound c

theorem circuit_gates_le (c : Config) (hn : 0 < c.n) : (circuit c hn).gates ≤ gateBound c := by
  simp only [circuit, Circuit.gates_comp, sampleFrameCircuit_gates, gateBound]
  apply Nat.add_le_add_left
  simp only [outputCircuit, Circuit.gates_bundle]
  calc
    _ ≤ ∑ _p : Fin (outputLength c), publicWordGateBound c := by
      apply Finset.sum_le_sum
      intro p _
      refine Fin.addCases (fun f => ?_) (fun j => ?_) p
      · simp only [Fin.addCases_left, Circuit.gates_mapOutput]
        exact publicWord_gates_le c _
      · simp
    _ = _ := by simp

def literalBound (c : Config) := inputLength c+gateBound c*(2*(inputLength c+gateBound c)+3)+
  outputLength c*(inputLength c+gateBound c+2)+3

theorem circuit_literal_le (c : Config) (hn : 0 < c.n) :
    NandTM2Framing.literalSize (circuit c hn) ≤ literalBound c :=
  CompilerTagCircuit.literalSize_le_of_gates_le _ _ (circuit_gates_le c hn)

def timeBound (c : Config) := 24*(inputLength c+literalBound c)^2

theorem circuit_clock_le (c : Config) (hn : 0 < c.n) :
    NandTM2Framing.totalClock (circuit c hn) ≤ timeBound c := by
  have h := NandTM2Framing.totalClock_le (circuit c hn) (fun _ => false)
  simp only [List.length_ofFn] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_left (circuit_literal_le c hn) _) 2))

theorem circuit_control_le (c : Config) (hn : 0 < c.n) :
    (ConcreteFramedVerifierTM2.controlBits (circuit c hn)).length ≤ 434*(literalBound c+30)^2 :=
  (ConcreteFramedVerifierTM2.controlBits_bound _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (circuit_literal_le c hn) 30) 2))

def outputsInTime (c : Config) (hc : c.Fits) (hn : 0 < c.n)
    (G : Matrix (Fin c.n) (Fin c.k) (ZMod c.q)) (t : Fin c.n → ZMod c.q) (tape : KeyTape c) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine (circuit c hn))
      (List.ofFn (rawInput c G t tape)) (some (List.ofFn (outputBits c (keyGen c G t tape))))
      (timeBound c) where
  steps := NandTM2Framing.totalClock (circuit c hn)
  evals_in_steps := by
    simpa only [NandTM2Framing.outputsInExactTime, circuit_original c hc] using
      (NandTM2Framing.outputsInExactTime (circuit c hn) (rawInput c G t tape)).evals_in_steps
  steps_le_m := circuit_clock_le c hn

def compilerOutputsInTime (p : Compiler.Parameters)
    (G : Matrix (Fin (Config.ofCompiler p).n) (Fin (Config.ofCompiler p).k) (ZMod (Config.ofCompiler p).q))
    (t : Fin (Config.ofCompiler p).n → ZMod (Config.ofCompiler p).q) (tape : KeyTape (Config.ofCompiler p)) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine (circuit (Config.ofCompiler p) (Compiler.parameter_n_pos p)))
      (List.ofFn (rawInput (Config.ofCompiler p) G t tape))
      (some (List.ofFn (outputBits (Config.ofCompiler p) (keyGen (Config.ofCompiler p) G t tape))))
      (timeBound (Config.ofCompiler p)) := outputsInTime _ (ofCompiler_fits p) (Compiler.parameter_n_pos p) G t tape

def runOutput (c : Config) (hn : 0 < c.n) (x : Fin (inputLength c) → Bool) : Option (List Bool) :=
  (NandTM2Framing.run (NandTM2Framing.header (inputLength c)) (NandTM2Framing.suffix (circuit c hn))
    (NandTM2Framing.totalClock (circuit c hn))
    (initList (NandTM2Framing.circuitMachine (circuit c hn)) (List.ofFn x))).map (fun st => st.stk .output)

theorem runOutput_eq (c : Config) (hn : 0 < c.n) (x : Fin (inputLength c) → Bool) :
    runOutput c hn x = some (List.ofFn ((circuit c hn).eval x)) := by
  unfold runOutput
  rw [NandTM2Framing.circuit_run]
  rfl

def machineBits (c : Config) (hn : 0 < c.n) (x : Fin (inputLength c) → Bool) : Fin (outputLength c) → Bool :=
  ((runOutput c hn x).bind (NandTM2.vectorDecode (outputLength c))).getD (fun _ => false)

theorem machineBits_eq (c : Config) (hn : 0 < c.n) (x : Fin (inputLength c) → Bool) :
    machineBits c hn x = (circuit c hn).eval x := by
  unfold machineBits
  rw [runOutput_eq]
  change (NandTM2.vectorDecode _ (List.ofFn ((circuit c hn).eval x))).getD _ = _
  rw [NandTM2.vectorDecode_ofFn]
  rfl

def outputPublicValue (c : Config) (bits : Fin (outputLength c) → Bool) (f : PublicField c) : ZMod c.q :=
  (wordValue (bits ∘ outputPublicWire c f) : ZMod c.q)

theorem outputPublicValue_encode (c : Config) (hc : c.Fits)
    (result : PublicKey c × (Fin c.m → Bool)) (f : PublicField c) :
    outputPublicValue c (outputBits c result) f = publicValues c result.1 f := by
  rw [outputPublicValue, outputBits_public, ← KEStatementEncoding.decodeNat_eq_wordValue,
    KEStatementEncoding.decodeNat_encodeNat, Nat.mod_eq_of_lt ((ZMod.val_lt _).trans_le hc), ZMod.natCast_zmod_val]

def decodeResult (c : Config) (bits : Fin (outputLength c) → Bool) : PublicKey c × (Fin c.m → Bool) :=
  ((((fun i j => outputPublicValue c bits (.inl (.inl (i,j)))),
      (fun i => outputPublicValue c bits (.inl (.inr i)))),
     ((fun i j => outputPublicValue c bits (.inr (.inl (i,j)))),
      (fun i => outputPublicValue c bits (.inr (.inr i))))),
    (fun j => bits (j.natAdd (publicCount c*c.bq))))

theorem decodeResult_encode (c : Config) (hc : c.Fits) (result : PublicKey c × (Fin c.m → Bool)) :
    decodeResult c (outputBits c result) = result := by
  rcases result with ⟨⟨⟨A,a⟩,⟨G,t⟩⟩,s⟩
  simp only [decodeResult, outputPublicValue_encode c hc]
  simp [publicValues, outputBits]

def machineKeyGen (c : Config) (hn : 0 < c.n)
    (G : Matrix (Fin c.n) (Fin c.k) (ZMod c.q)) (t : Fin c.n → ZMod c.q) (tape : KeyTape c) :
    PublicKey c × (Fin c.m → Bool) := decodeResult c (machineBits c hn (rawInput c G t tape))

theorem machineKeyGen_eq (c : Config) (hc : c.Fits) (hn : 0 < c.n)
    (G : Matrix (Fin c.n) (Fin c.k) (ZMod c.q)) (t : Fin c.n → ZMod c.q) (tape : KeyTape c) :
    machineKeyGen c hn G t tape = keyGen c G t tape := by
  rw [machineKeyGen, machineBits_eq, circuit_original c hc, decodeResult_encode c hc]

/-- Same original full tape law, including actual residue and rank-modulo bias. -/
theorem machineKeyGen_law (c : Config) (hc : c.Fits) (hn : 0 < c.n)
    (G : Matrix (Fin c.n) (Fin c.k) (ZMod c.q)) (t : Fin c.n → ZMod c.q) :
    (uniform (KeyTape c)).map (machineKeyGen c hn G t) = fullKeyLaw c G t := by
  unfold fullKeyLaw
  congr 1
  funext tape
  exact machineKeyGen_eq c hc hn G t tape

/-- The emitted x satisfies the original exact Hamming-weight condition. -/
theorem machineKeyGen_weight (c : Config) (hc : c.Fits) (hn : 0 < c.n)
    (G : Matrix (Fin c.n) (Fin c.k) (ZMod c.q)) (t : Fin c.n → ZMod c.q) (tape : KeyTape c) :
    weight (machineKeyGen c hn G t tape).2 = c.h := by
  rw [machineKeyGen_eq c hc hn]
  exact sampleX_weight c tape

end NuSeal.InnerMatrixKeyGenCircuit
