import Theoretical.Transfer.Classical.EncodedClassicalOriginalPrograms
import Theoretical.Transfer.Classical.EncodedINDClassicalNativeExperiment
import Theoretical.Encryption.Encoded.EncodedOriginalPublicPreprocessingResources
import Theoretical.Transfer.Classical.EncodedClassicalOriginalBackendFamilies

/-! A literal public honest-encryption sampler. The runtime public key is an
ordinary input, the payload has its existing complete noisy law, and every
coordinate uses an independent execution of the actual outer encryption.
The extra operation is only an explicit uniform fair tape, implemented by
wires. No whole-encryption oracle or new sampling assumption is introduced. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EquivalentKeyNativeEncryption
open EncodedOracleDAG FiniteRealLaw WrapperResources

namespace Generic
variable {σ : Signature} {p L w keyBits known tape : Nat}

@[simp] theorem ofNand_gates {n o : Nat} (c : NandArithmetic.Circuit n o) :
    (Circuit.ofNand (σ := σ) c).program.gates = c.gates := Program.gates_ofNand c.program

def tapeSignature (tape : Nat) : Signature where
  Op := Unit
  finite := inferInstance
  inputArity _ := 0
  outputArity _ := tape

abbrev signature (σ : Signature) (tape : Nat) := sumSignature σ (tapeSignature tape)

def implementation (impl : ClassicalOracleBackend.Implementation σ) (tape : Nat) :
    ClassicalOracleBackend.Implementation (signature σ tape) :=
  EncodedClassicalOriginalPrimitives.sumImplementation impl
    (fun _ => EncodedClassicalOriginalPrimitives.fairBits tape)

def semantics (sem : Semantics σ) (tape : Nat) : Semantics (signature σ tape) :=
  sumSemantics sem (fun _ _ => uniform (Bits tape))

theorem implementation_semantics (impl : ClassicalOracleBackend.Implementation σ) (tape : Nat) :
    ClassicalOracleBackend.semantics (implementation impl tape) =
      semantics (ClassicalOracleBackend.semantics impl) tape := by
  funext op x
  cases op with
  | inl op => rfl
  | inr op => exact EncodedClassicalOriginalPrimitives.fairBits_law tape x

/-- The payload graph receives the public word, message bit, and fresh tape. -/
def samplePayload (M : NandArithmetic.Circuit (p+(1+tape)) L) :
    Circuit (signature σ tape) (p+1) L :=
  ((EncodedCommonOracle.callAlways (σ := signature σ tape) (.inr ()) Fin.elim0).keepInput).comp
    (Circuit.ofNand (M.relabel (Fin.addCases
      (fun i : Fin p => (i.castAdd 1).castAdd tape)
      (Fin.addCases (fun i : Fin 1 => (i.natAdd p).castAdd tape)
        (fun i : Fin tape => i.natAdd (p+1))))))

theorem samplePayload_eval (sem : Semantics σ)
    (M : NandArithmetic.Circuit (p+(1+tape)) L) (pub : Bits p) (b : Bool) :
    (samplePayload (σ := σ) M).eval (semantics sem tape)
      (Fin.append pub (fun _ : Fin 1 => b)) =
    (uniform (Bits tape)).map (fun t => M.eval (Fin.append pub (Fin.append (fun _ : Fin 1 => b) t))) := by
  apply eq_of_expect_eq
  intro test
  simp only [samplePayload, Circuit.eval_comp, Circuit.eval_keepInput,
    EncodedCommonOracle.callAlways_eval, Circuit.eval_ofNand, expect_bind, expect_map, expect_pure]
  change (uniform (Bits tape)).expect _ = _
  apply expect_congr
  intro t
  congr 1
  rw [NandArithmetic.Circuit.eval_relabel]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [Fin.append, Fin.addCases]
  · refine Fin.addCases (fun q => ?_) (fun q => ?_) j <;> simp [Fin.append, Fin.addCases] ; omega

abbrev workWidth (keyBits known L : Nat) := (keyBits+(known+known))+L

def encodeWork (keys : Bits keyBits) (known0 known1 : Bits known) (payload : Bits L) :
    Bits (workWidth keyBits known L) :=
  Fin.append (Fin.append keys (Fin.append known0 known1)) payload

def prepare (i : Fin L) : NandArithmetic.Circuit
    (workWidth keyBits known L) ((1+(keyBits+known))+1) :=
  let one := (KESelectorCircuit.constants (i.natAdd (keyBits+(known+known)))).mapOutput
    (fun _ : Fin 1 => 1)
  ((one.fanout ((NandArithmetic.Circuit.select
    (fun j : Fin keyBits => (j.castAdd (known+known)).castAdd L)).fanout
      (NandArithmetic.Circuit.muxWords
        (NandArithmetic.Circuit.select (fun _ : Fin 1 => i.natAdd (keyBits+(known+known))))
        (NandArithmetic.Circuit.select (fun j : Fin known => ((j.natAdd known).natAdd keyBits).castAdd L))
        (NandArithmetic.Circuit.select (fun j : Fin known => ((j.castAdd known).natAdd keyBits).castAdd L))))).fanout one)

theorem prepare_eval (i : Fin L) (keys : Bits keyBits) (known0 known1 : Bits known)
    (payload : Bits L) :
    (prepare i).eval (encodeWork keys known0 known1 payload) =
      EncodedCommonOracle.encryptionInput true keys (if payload i then known1 else known0) := by
  simp only [prepare, NandArithmetic.Circuit.eval_fanout,
    NandArithmetic.Circuit.eval_mapOutput, KESelectorCircuit.constants_eval,
    NandArithmetic.Circuit.eval_muxWords, NandArithmetic.Circuit.eval_select]
  have hk : encodeWork keys known0 known1 payload ∘
      (fun j : Fin keyBits => (j.castAdd (known+known)).castAdd L) = keys := by
    funext j; simp only [encodeWork, Function.comp_def, Fin.append_left]
  have h0 : encodeWork keys known0 known1 payload ∘
      (fun j : Fin known => ((j.castAdd known).natAdd keyBits).castAdd L) = known0 := by
    funext j; simp only [encodeWork, Function.comp_def, Fin.append_left, Fin.append_right]
  have h1 : encodeWork keys known0 known1 payload ∘
      (fun j : Fin known => ((j.natAdd known).natAdd keyBits).castAdd L) = known1 := by
    funext j; simp only [encodeWork, Function.comp_def, Fin.append_left, Fin.append_right]
  rw [hk,h0,h1]
  simp only [Function.comp_apply, encodeWork, Fin.append_right]
  change Fin.append (Fin.append (fun _ : Fin 1 => true)
    (Fin.append keys (if payload i then known1 else known0))) (fun _ : Fin 1 => true) = _
  rw [EncodedCommonOracle.append_singleton]
  rfl

@[simp] theorem prepare_gates (i : Fin L) :
    (prepare (keyBits := keyBits) (known := known) i).gates = 6+8*known := by
  simp [prepare]
  omega

/-- Preprocessing reads the public input once; it never depends on the message. -/
def work (pre : NandArithmetic.Circuit p (keyBits+(known+known))) :
    Circuit (signature σ tape) ((p+1)+L) (workWidth keyBits known L) :=
  (Circuit.ofNand (pre.relabel (fun i => (i.castAdd 1).castAdd L))).fanout
    (Circuit.select (fun i => i.natAdd (p+1)))

theorem work_eval (sem : Semantics σ) (pre : NandArithmetic.Circuit p (keyBits+(known+known)))
    (pub : Bits p) (b : Bool) (payload : Bits L) :
    (work (σ := σ) (tape := tape) pre).eval (semantics sem tape)
      (Fin.append (Fin.append pub (fun _ : Fin 1 => b)) payload) =
      pure (Fin.append (pre.eval pub) payload) := by
  simp only [work, Circuit.eval_fanout, Circuit.eval_ofNand,
    NandArithmetic.Circuit.eval_relabel, Circuit.eval_select, FiniteRealLaw.pure_bind, law_map_pure]
  congr 2 <;> funext i <;> simp only [Function.comp_def, Fin.append_left, Fin.append_right]

def circuit (M : NandArithmetic.Circuit (p+(1+tape)) L)
    (pre : NandArithmetic.Circuit p (keyBits+(known+known)))
    (enc : Circuit σ ((1+(keyBits+known))+1) w) : Circuit (signature σ tape) (p+1) (L*w) :=
  ((samplePayload M).keepInput.comp (work pre)).comp
    (Circuit.bundleCount (fun i : Fin L => (Circuit.ofNand (prepare i)).comp
      (enc.inl (tapeSignature tape))))

/-- The complete conditional law, with independent outer randomness per coordinate. -/
theorem circuit_eval (sem : Semantics σ)
    (M : NandArithmetic.Circuit (p+(1+tape)) L)
    (pre : NandArithmetic.Circuit p (keyBits+(known+known)))
    (enc : Circuit σ ((1+(keyBits+known))+1) w)
    (pub : Bits p) (b : Bool) (keys : Bits keyBits) (known0 known1 : Bits known)
    (hpre : pre.eval pub = Fin.append keys (Fin.append known0 known1)) :
    (circuit M pre enc).eval (semantics sem tape) (Fin.append pub (fun _ : Fin 1 => b)) =
      ((uniform (Bits tape)).map
        (fun t => M.eval (Fin.append pub (Fin.append (fun _ : Fin 1 => b) t)))).bind
        (fun payload => (independent (fun i : Fin L =>
          enc.eval sem (EncodedCommonOracle.encryptionInput true keys
            (if payload i then known1 else known0)))).map Circuit.flattenBundle) := by
  apply eq_of_expect_eq
  intro test
  simp only [circuit, Circuit.eval_comp, Circuit.eval_keepInput, samplePayload_eval,
    expect_bind, expect_map, work_eval, expect_pure]
  apply expect_congr
  intro t
  rw [hpre]
  change ((Circuit.bundleCount _).eval _ (encodeWork keys known0 known1 _)).expect test = _
  rw [Circuit.eval_bundleCount]
  rw [expect_map]
  apply congrArg (fun μ : FiniteRealLaw (Fin L → Bits w) => μ.expect (fun a => test (Circuit.flattenBundle a)))
  apply congrArg independent
  funext i
  rw [Circuit.eval_comp, Circuit.eval_ofNand, prepare_eval, FiniteRealLaw.pure_bind]
  simp only [semantics, Circuit.eval_inl, leftSemantics_sum]

/-- Lowering reserves disjoint fair bits at every actual primitive site. -/
def primitive (impl : ClassicalOracleBackend.Implementation σ)
    (M : NandArithmetic.Circuit (p+(1+tape)) L)
    (pre : NandArithmetic.Circuit p (keyBits+(known+known)))
    (enc : Circuit σ ((1+(keyBits+known))+1) w) : ClassicalOracleBackend.Primitive (p+1) (L*w) :=
  ClassicalOracleBackend.compiledPrimitive (implementation impl tape) (circuit M pre enc)

@[simp] theorem primitive_law (impl : ClassicalOracleBackend.Implementation σ)
    (M : NandArithmetic.Circuit (p+(1+tape)) L)
    (pre : NandArithmetic.Circuit p (keyBits+(known+known)))
    (enc : Circuit σ ((1+(keyBits+known))+1) w) (x : Bits (p+1)) :
    (primitive impl M pre enc).law x =
      (circuit M pre enc).eval (semantics (ClassicalOracleBackend.semantics impl) tape) x := by
  rw [primitive, ClassicalOracleBackend.compiledPrimitive_law, implementation_semantics]


@[simp] theorem circuit_constants
    (M : NandArithmetic.Circuit (p+(1+tape)) L)
    (pre : NandArithmetic.Circuit p (keyBits+(known+known)))
    (enc : Circuit σ ((1+(keyBits+known))+1) w) :
    (circuit M pre enc).program.constants = 1+L*enc.program.constants := by
  simp [circuit, samplePayload, work, EncodedCommonOracle.callAlways,
    Circuit.keepInput, Circuit.ofNand, Circuit.select, Program.constants]

@[simp] theorem circuit_gates
    (M : NandArithmetic.Circuit (p+(1+tape)) L)
    (pre : NandArithmetic.Circuit p (keyBits+(known+known)))
    (enc : Circuit σ ((1+(keyBits+known))+1) w) :
    (circuit M pre enc).program.gates = M.gates+pre.gates+L*((6+8*known)+enc.program.gates) := by
  simp [circuit, samplePayload, work, EncodedCommonOracle.callAlways,
    Circuit.keepInput, Circuit.select, Program.gates]

@[simp] theorem circuit_oracleCost
    (M : NandArithmetic.Circuit (p+(1+tape)) L)
    (pre : NandArithmetic.Circuit p (keyBits+(known+known)))
    (enc : Circuit σ ((1+(keyBits+known))+1) w)
    (price : (signature σ tape).Op → Nat) :
    (circuit M pre enc).program.oracleCost price =
      price (.inr ())+L*enc.program.oracleCost (price ∘ Sum.inl) := by
  simp [circuit, samplePayload, work, EncodedCommonOracle.callAlways,
    Circuit.keepInput, Circuit.ofNand, Circuit.select, Program.oracleCost]

/-- The sampler's real TM2 clock, finite control and stored wires are all
polynomial whenever its actual constituent circuits and tapes are. -/
theorem primitive_polynomial
    {σ : Nat → Signature} {p L w keyBits known tape : Nat → Nat}
    (impl : ∀ N, ClassicalOracleBackend.Implementation (σ N))
    (M : ∀ N, NandArithmetic.Circuit (p N+(1+tape N)) (L N))
    (pre : ∀ N, NandArithmetic.Circuit (p N) (keyBits N+(known N+known N)))
    (enc : ∀ N, Circuit (σ N) ((1+(keyBits N+known N))+1) (w N))
    (hp : PolynomiallyBounded p) (hL : PolynomiallyBounded L)
    (hw : PolynomiallyBounded w) (hknown : PolynomiallyBounded known)
    (htape : PolynomiallyBounded tape)
    (hM : PolynomiallyBounded (fun N => (M N).gates))
    (hpre : PolynomiallyBounded (fun N => (pre N).gates))
    (hconst : PolynomiallyBounded (fun N => (enc N).program.constants))
    (hgate : PolynomiallyBounded (fun N => (enc N).program.gates))
    (hcoins : PolynomiallyBounded (fun N => (enc N).program.oracleCost
      (fun op => (impl N op).coins)))
    (hcost : PolynomiallyBounded (fun N => (enc N).program.oracleCost
      (fun op => (impl N op).circuit.gates+2*(σ N).outputArity op))) :
    ClassicalOracleBackend.PolynomialFamily
      (fun N => primitive (impl N) (M N) (pre N) (enc N)) := by
  apply ClassicalOracleBackend.compiled_polynomialFamily
    (fun N => implementation (impl N) (tape N)) (fun N => circuit (M N) (pre N) (enc N))
    (polynomiallyBounded_add hp (polynomiallyBounded_const 1))
    (polynomiallyBounded_mul hL hw)
  · simpa only [circuit_constants] using polynomiallyBounded_add
      (polynomiallyBounded_const 1) (polynomiallyBounded_mul hL hconst)
  · simpa only [circuit_gates] using polynomiallyBounded_add
      (polynomiallyBounded_add hM hpre)
      (polynomiallyBounded_mul hL (polynomiallyBounded_add
        (polynomiallyBounded_add (polynomiallyBounded_const 6)
          (polynomiallyBounded_mul (polynomiallyBounded_const 8) hknown)) hgate))
  · simpa only [circuit_oracleCost, implementation,
      EncodedClassicalOriginalPrimitives.sumImplementation,
      EncodedClassicalOriginalPrimitives.fairBits, Function.comp_def] using
      polynomiallyBounded_add htape (polynomiallyBounded_mul hL hcoins)
  · simpa only [circuit_oracleCost, implementation,
      EncodedClassicalOriginalPrimitives.sumImplementation,
      EncodedClassicalOriginalPrimitives.fairBits, Function.comp_def,
      NandArithmetic.Circuit.gates_select, signature, sumSignature, tapeSignature, Nat.zero_add, Sum.elim_inl, Sum.elim_inr] using
      polynomiallyBounded_add (polynomiallyBounded_mul (polynomiallyBounded_const 2) htape)
        (polynomiallyBounded_mul hL hcost)



/-- Measured constituent bounds subsume all primitive tapes and gate costs. -/
theorem primitive_polynomial_measured
    {σ : Nat → Signature} {p L w keyBits known tape : Nat → Nat}
    (impl : ∀ N, ClassicalOracleBackend.Implementation (σ N))
    (M : ∀ N, NandArithmetic.Circuit (p N+(1+tape N)) (L N))
    (pre : ∀ N, NandArithmetic.Circuit (p N) (keyBits N+(known N+known N)))
    (enc : ∀ N, Circuit (σ N) ((1+(keyBits N+known N))+1) (w N))
    (hp : PolynomiallyBounded p) (hL : PolynomiallyBounded L)
    (hw : PolynomiallyBounded w) (hknown : PolynomiallyBounded known)
    (htape : PolynomiallyBounded tape)
    (hM : PolynomiallyBounded (fun N => (M N).gates))
    (hpre : PolynomiallyBounded (fun N => (pre N).gates))
    (hconst : PolynomiallyBounded (fun N => (enc N).program.constants))
    (hgate : PolynomiallyBounded (fun N => (enc N).program.gates))
    (hcost : PolynomiallyBounded (fun N => (enc N).program.oracleCost
      (fun op => ClassicalOracleBackend.measuredResource (impl N op)))) :
    ClassicalOracleBackend.PolynomialFamily
      (fun N => primitive (impl N) (M N) (pre N) (enc N)) := by
  apply EncodedClassicalOriginalBackendFamilies.compiled_polynomialFamily
    (fun N => implementation (impl N) (tape N)) (fun N => circuit (M N) (pre N) (enc N))
    (polynomiallyBounded_add hp (polynomiallyBounded_const 1))
    (polynomiallyBounded_mul hL hw)
  · simpa only [circuit_constants] using polynomiallyBounded_add
      (polynomiallyBounded_const 1) (polynomiallyBounded_mul hL hconst)
  · simpa only [circuit_gates] using polynomiallyBounded_add
      (polynomiallyBounded_add hM hpre)
      (polynomiallyBounded_mul hL (polynomiallyBounded_add
        (polynomiallyBounded_add (polynomiallyBounded_const 6)
          (polynomiallyBounded_mul (polynomiallyBounded_const 8) hknown)) hgate))
  · simpa only [circuit_oracleCost, implementation,
      EncodedClassicalOriginalPrimitives.sumImplementation, Function.comp_def] using
      polynomiallyBounded_add
        (EncodedClassicalOriginalPrimitives.fairBits_polynomialFamily tape htape)
        (polynomiallyBounded_mul hL hcost)

def discardContext {keyBits known context : Nat} :
    Fin (keyBits+(known+known)) → Fin (keyBits+(known+(known+context))) :=
  Fin.addCases (fun i => i.castAdd (known+(known+context)))
    (Fin.addCases (fun i => (i.castAdd (known+context)).natAdd keyBits)
      (fun i => ((i.castAdd context).natAdd known).natAdd keyBits))

theorem discardContext_eval {keyBits known context : Nat}
    (keys : Bits keyBits) (known0 known1 : Bits known) (ctx : Bits context) :
    Fin.append keys (Fin.append known0 (Fin.append known1 ctx)) ∘ discardContext =
      Fin.append keys (Fin.append known0 known1) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [discardContext, Function.comp_def, Fin.addCases_left, Fin.append_left]
  · refine Fin.addCases (fun q => ?_) (fun q => ?_) j <;>
      simp only [discardContext, Function.comp_def, Fin.addCases_right,
        Fin.addCases_left, Fin.append_left, Fin.append_right]

end Generic

end NuSeal.EquivalentKeyNativeEncryption
