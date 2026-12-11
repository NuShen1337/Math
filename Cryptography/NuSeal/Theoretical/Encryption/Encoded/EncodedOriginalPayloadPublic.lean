import Theoretical.Encryption.Encoded.EncodedOriginalPayloadGenerated

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! # The complete original public sample and descriptor as ordinary input bits
All original public fields are retained: source code, complete public compiler
tape, the separate M-key Extra, and all outer-OT first messages. The adversary's
prepared descriptor is appended unchanged. No honest-key validity is assumed.
-/
noncomputable section
namespace NuSeal.EncodedOriginalPayload
open InnerMatrixScheme FiniteRealLaw WrapperResources NandMachineFamilyResources

variable {s a m : Nat} (g : Compiler.EvaluatorGraph s a m) (N keyWidth : Nat)

abbrev OriginalPublic := ConcretePublicModel.Public g N (Generated.Extra g N) (Bits keyWidth)

def originalPublicWidth : Nat := s + (CompiledPublicData.tapeLength g N +
  (publicWidth (Generated.config g N) + CompiledPublicData.length g N * keyWidth))

def encodeOriginalPublic (p : OriginalPublic g N keyWidth) : Bits (originalPublicWidth g N keyWidth) :=
  Fin.append p.1.1 (Fin.append p.1.2.1 (Fin.append
    (encodePublic (Generated.config g N) p.1.2.2) (flattenBlocks p.2)))

/-- The public M key occupies its own block; it is not hidden inside KE statement bits. -/
def originalPublicSelector : Fin (publicWidth (Generated.config g N)) →
    Fin (originalPublicWidth g N keyWidth) :=
  fun i => ((i.castAdd (CompiledPublicData.length g N * keyWidth)).natAdd
    (CompiledPublicData.tapeLength g N)).natAdd s

@[simp] theorem originalPublicSelector_encode (p : OriginalPublic g N keyWidth) :
    encodeOriginalPublic g N keyWidth p ∘ originalPublicSelector g N keyWidth =
      encodePublic (Generated.config g N) p.1.2.2 := by
  funext i
  simp [originalPublicSelector, encodeOriginalPublic]

/-- A total mathematical decoder; canonical original public samples round-trip. -/
def decodeOriginalPublic (x : Bits (originalPublicWidth g N keyWidth)) : OriginalPublic g N keyWidth :=
  (((fun i => x (i.castAdd (CompiledPublicData.tapeLength g N +
        (publicWidth (Generated.config g N) + CompiledPublicData.length g N * keyWidth)))),
    (fun i => x ((i.castAdd (publicWidth (Generated.config g N) +
        CompiledPublicData.length g N * keyWidth)).natAdd s)),
    decodePublic (Generated.config g N) (x ∘ originalPublicSelector g N keyWidth)),
   fun i j => x ((((finProdFinEquiv (i,j)).natAdd (publicWidth (Generated.config g N))).natAdd
      (CompiledPublicData.tapeLength g N)).natAdd s))

@[simp] theorem decodeOriginalPublic_encode (p : OriginalPublic g N keyWidth) :
    decodeOriginalPublic g N keyWidth (encodeOriginalPublic g N keyWidth p) = p := by
  simp [decodeOriginalPublic, encodeOriginalPublic, originalPublicSelector, flattenBlocks,
    Function.comp_def]
  change ((p.1.1, p.1.2.1, decodePublic (Generated.config g N)
    (encodePublic (Generated.config g N) p.1.2.2)), p.2) = p
  rw [decodePublic_encodePublic (Generated.config g N)
    (ofCompiler_fits (CompiledPublicData.parameters g N))]

theorem encodeOriginalPublic_injective : Function.Injective (encodeOriginalPublic g N keyWidth) := by
  intro p q h
  have he := congrArg (decodeOriginalPublic g N keyWidth) h
  simpa only [decodeOriginalPublic_encode] using he

/-- The actual descriptor type/model is unchanged; this just retains its encoded bits. -/
def encodePublicDescription {dWidth : Nat} (p : OriginalPublic g N keyWidth) (d : Bits dWidth) :
    Bits (originalPublicWidth g N keyWidth+dWidth) :=
  Fin.append (encodeOriginalPublic g N keyWidth p) d

def decodeContextPublic {dWidth : Nat} (x : Bits (originalPublicWidth g N keyWidth+dWidth)) :
    OriginalPublic g N keyWidth :=
  decodeOriginalPublic g N keyWidth (fun i => x (i.castAdd dWidth))

def decodeContextDescription {dWidth : Nat} (x : Bits (originalPublicWidth g N keyWidth+dWidth)) : Bits dWidth :=
  fun i => x (i.natAdd (originalPublicWidth g N keyWidth))

@[simp] theorem decodeContextPublic_encode {dWidth : Nat}
    (p : OriginalPublic g N keyWidth) (d : Bits dWidth) :
    decodeContextPublic g N keyWidth (encodePublicDescription g N keyWidth p d) = p := by
  simp [decodeContextPublic, encodePublicDescription]

@[simp] theorem decodeContextDescription_encode {dWidth : Nat}
    (p : OriginalPublic g N keyWidth) (d : Bits dWidth) :
    decodeContextDescription g N keyWidth (encodePublicDescription g N keyWidth p d) = d := by
  funext i
  simp [decodeContextDescription, encodePublicDescription]

def publicDescriptionSelector (dWidth : Nat) : Fin (publicWidth (Generated.config g N)) →
    Fin (originalPublicWidth g N keyWidth+dWidth) :=
  fun i => (originalPublicSelector g N keyWidth i).castAdd dWidth

@[simp] theorem publicDescriptionSelector_encode {dWidth : Nat}
    (p : OriginalPublic g N keyWidth) (d : Bits dWidth) :
    encodePublicDescription g N keyWidth p d ∘ publicDescriptionSelector g N keyWidth dWidth =
      encodePublic (Generated.config g N) p.1.2.2 := by
  funext i
  simp [encodePublicDescription, publicDescriptionSelector, encodeOriginalPublic,
    originalPublicSelector]

/-- The fixed graph reads the full public/context word and then selects Mpk. -/
def publicDescriptionCircuit (dWidth : Nat) : NandArithmetic.Circuit
    ((originalPublicWidth g N keyWidth+dWidth)+
      (1+repeatedTapeWidth (Generated.config g N) (OriginalAlgorithms.repeatCount N)))
    (OriginalAlgorithms.repeatCount N*(Generated.config g N).payloadLength) :=
  contextCircuit (Generated.config g N) (OriginalAlgorithms.repeatCount N)
    (originalPublicWidth g N keyWidth+dWidth) (publicDescriptionSelector g N keyWidth dWidth)

/-- Unconditional original-law closure on the actual complete public sample and d. -/
theorem publicDescriptionCircuit_law {dWidth : Nat}
    (p : OriginalPublic g N keyWidth) (d : Bits dWidth) (b : Bool) :
    (uniform (Bits (repeatedTapeWidth (Generated.config g N) (OriginalAlgorithms.repeatCount N)))).map
      (fun tape => (publicDescriptionCircuit g N keyWidth dWidth).eval
        (Fin.append (encodePublicDescription g N keyWidth p d) (Fin.append (fun _ : Fin 1 => b) tape))) =
      Generated.repeatedPayload g N (OriginalAlgorithms.repeatCount N) p b :=
  generatedContext_law g N _ _ _ p (publicDescriptionSelector_encode g N keyWidth p d) b

/-- Extra runtime slots (e.g. KE keys/known words) precede P,d without changing M. -/
def fullContextSelector (leading dWidth : Nat) : Fin (publicWidth (Generated.config g N)) →
    Fin (leading+(originalPublicWidth g N keyWidth+dWidth)) :=
  fun i => (publicDescriptionSelector g N keyWidth dWidth i).natAdd leading

theorem fullContext_law {leading dWidth : Nat} (extras : Bits leading)
    (p : OriginalPublic g N keyWidth) (d : Bits dWidth) (b : Bool) :
    (uniform (Bits (repeatedTapeWidth (Generated.config g N) (OriginalAlgorithms.repeatCount N)))).map
      (fun tape => (contextCircuit (Generated.config g N) (OriginalAlgorithms.repeatCount N)
        (leading+(originalPublicWidth g N keyWidth+dWidth))
        (fullContextSelector g N keyWidth leading dWidth)).eval
          (Fin.append (Fin.append extras (encodePublicDescription g N keyWidth p d))
            (Fin.append (fun _ : Fin 1 => b) tape))) =
      Generated.repeatedPayload g N (OriginalAlgorithms.repeatCount N) p b := by
  apply generatedContext_law
  funext i
  simp [fullContextSelector, publicDescriptionSelector, encodePublicDescription,
    originalPublicSelector, encodeOriginalPublic]

/-- Exact nested context layout used by the common-oracle wrapper. -/
def oracleContextWidth (keyBits known dWidth : Nat) : Nat :=
  keyBits+(known+(known+(originalPublicWidth g N keyWidth+dWidth)))

def oraclePublicSelector (keyBits known dWidth : Nat) :
    Fin (publicWidth (Generated.config g N)) → Fin (oracleContextWidth g N keyWidth keyBits known dWidth) :=
  fun i => (((publicDescriptionSelector g N keyWidth dWidth i).natAdd known).natAdd known).natAdd keyBits

/-- The concrete M parameter, with ordinary KE slots followed by explicit P,d. -/
def oraclePayloadCircuit (keyBits known dWidth : Nat) : NandArithmetic.Circuit
    (oracleContextWidth g N keyWidth keyBits known dWidth+
      (1+repeatedTapeWidth (Generated.config g N) (OriginalAlgorithms.repeatCount N)))
    (OriginalAlgorithms.repeatCount N*(Generated.config g N).payloadLength) :=
  contextCircuit (Generated.config g N) (OriginalAlgorithms.repeatCount N)
    (oracleContextWidth g N keyWidth keyBits known dWidth)
    (oraclePublicSelector g N keyWidth keyBits known dWidth)

/-- The original payload kernel, with neither a payload-law nor bit-layout premise. -/
theorem oraclePayloadCircuit_law {keyBits known dWidth : Nat}
    (keys : Bits keyBits) (known0 known1 : Bits known)
    (p : OriginalPublic g N keyWidth) (d : Bits dWidth) (b : Bool) :
    (uniform (Bits (repeatedTapeWidth (Generated.config g N) (OriginalAlgorithms.repeatCount N)))).map
      (fun tape => (oraclePayloadCircuit g N keyWidth keyBits known dWidth).eval
        (Fin.append (Fin.append keys (Fin.append known0 (Fin.append known1
          (encodePublicDescription g N keyWidth p d))))
          (Fin.append (fun _ : Fin 1 => b) tape))) =
      Generated.repeatedPayload g N (OriginalAlgorithms.repeatCount N) p b := by
  apply generatedContext_law
  funext i
  simp [oraclePublicSelector, publicDescriptionSelector, encodePublicDescription,
    originalPublicSelector, encodeOriginalPublic]

/-- The complete public word is charged using the original compiler dimensions. -/
theorem originalPublicWidth_polynomiallyBounded (s a m keyWidth : Nat → Nat)
    (g : ∀ N, Compiler.EvaluatorGraph (s N) (a N) (m N))
    (hs : PolynomiallyBounded s) (hm : PolynomiallyBounded m) (hkey : PolynomiallyBounded keyWidth) :
    PolynomiallyBounded (fun N => originalPublicWidth (g N) N (keyWidth N)) := by
  have hn := generated_n_polynomiallyBounded s a m g hm
  have hb := polynomiallyBounded_of_le hn
    (fun N => parameter_b_le_n (CompiledPublicData.parameters (g N) N))
  have hk := parameter_coefficients_polynomiallyBounded
    (fun N => CompiledPublicData.parameters (g N) N) hn
  have hp := (encoding_polynomiallyBounded (fun N => Generated.config (g N) N) hn hb hk).1
  unfold originalPublicWidth
  exact polynomiallyBounded_add hs
    (polynomiallyBounded_add (generated_publicTape_polynomiallyBounded s a m g hm)
      (polynomiallyBounded_add hp
        (polynomiallyBounded_mul (generated_witness_polynomiallyBounded s a m g hm) hkey)))

end NuSeal.EncodedOriginalPayload
