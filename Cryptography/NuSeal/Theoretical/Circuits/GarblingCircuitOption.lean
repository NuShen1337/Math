import Theoretical.Circuits.GarblingCircuitCanonical
import Theoretical.Circuits.KESelectorCircuit

/-!
# Option Bool output adaptation for the actual KE selector graph

The original KE function returns Option Bool. Its existing canonical two-bit
encoding is retained, and a separate outer acceptance bit records label
verification. Thus `some none` is a successful evaluation of the KE function,
not garbling rejection. All three NAND output bits have canonical semantics.
-/
namespace NuSeal.GarblingCircuit
open NandArithmetic Garbling FiniteRealLaw

/-- Concrete two-output DAGs whose complete output is the canonical KE encoding.
This is a restriction of actual circuit syntax, not an arbitrary-function compiler. -/
abbrev OptionCircuit (a cg : Nat) :=
  {c : Bounded a 2 cg // ∀ x, c.val.eval x =
    KESelectorCircuit.encodeOutput (KESelectorCircuit.parseOutput (c.val.eval x))}

def evaluateOption {a cg : Nat} (c : OptionCircuit a cg) (x : Bits a) : Option Bool :=
  KESelectorCircuit.parseOutput (c.val.val.eval x)

/-- Any proved concrete graph refinement supplies the canonicality restriction. -/
def optionCircuitOfGraph {a cg : Nat} (c : Bounded a 2 cg) (value : Bits a → Option Bool)
    (hgraph : ∀ x, c.val.eval x = KESelectorCircuit.encodeOutput (value x)) : OptionCircuit a cg :=
  ⟨c, fun x => by rw [hgraph x, KESelectorCircuit.parseOutput_encode]⟩

@[simp] theorem optionCircuitOfGraph_evaluate {a cg : Nat} (c : Bounded a 2 cg)
    (value : Bits a → Option Bool) (hgraph : ∀ x, c.val.eval x = KESelectorCircuit.encodeOutput (value x)) :
    evaluateOption (optionCircuitOfGraph c value hgraph) = value := by
  funext x
  simp [evaluateOption, optionCircuitOfGraph, hgraph]

abbrev OptionSyntax (a r k cg : Nat) :=
  Program a (Bits r) (Bits k) (OptionCircuit a cg) (Option Bool)

/-- Image syntax retains its actual circuit. Guards contain only the encoded output. -/
def liftOptionProgram {a r k cg : Nat} : OptionSyntax a r k cg → Syntax a r k 2 cg
  | .image c mask images => .image c.val mask images
  | .guard value tags selected => .guard (KESelectorCircuit.encodeOutput value) tags selected

/-- The inner output encoding preserves the complete outer rejection semantics. -/
theorem liftOptionProgram_eval {a r k fg cg : Nat} (f : Bounded (1+r) k fg)
    (p : OptionSyntax a r k cg) (x : Raw a r) :
    (liftOptionProgram p).eval (first f) evaluate parse x =
      (p.eval (first f) evaluateOption parse x).map KESelectorCircuit.encodeOutput := by
  cases p with
  | image c mask images =>
    change (if h : ∀ i, first f false (labels x i).2 = images i (labelBits mask (labels x) i)
      then some (evaluate c.val (labelBits mask (labels x))) else none) = _
    simp only [Program.eval, parseAndRun, parse, imageVerifier, Option.bind_some]
    split_ifs with h
    · change some (c.val.val.eval _) = some (KESelectorCircuit.encodeOutput (evaluateOption c _))
      exact congrArg some (c.property _)
    · rfl
  | guard value tags selected =>
    change (if ∀ i, (labels x i).1 = tags i ∧
      first f false (labels x i).2 = first f false (selected i)
      then some (KESelectorCircuit.encodeOutput value) else none) = _
    simp only [Program.eval, parseAndRun, parse, constantGuard, Option.bind_some]
    split_ifs <;> rfl

/-- Ordinary explicit NAND code with two inner output bits and one outer acceptance bit. -/
def optionCode {a r k fg cg : Nat} (f : Bounded (1+r) k fg) (p : OptionSyntax a r k cg) :
    Executable a r k 2 fg cg := compile f (liftOptionProgram p)

/-- The outer Option is garbling rejection; the inner Option is the KE function result. -/
def runOption {a r k fg cg : Nat} (c : Executable a r k 2 fg cg) (x : Raw a r) : Option (Option Bool) :=
  (run c x).map KESelectorCircuit.parseOutput

@[simp] theorem parse_encode_outer (x : Option (Option Bool)) :
    (x.map KESelectorCircuit.encodeOutput).map KESelectorCircuit.parseOutput = x := by
  cases x <;> simp

@[simp] theorem optionCode_run {a r k fg cg : Nat} (f : Bounded (1+r) k fg)
    (p : OptionSyntax a r k cg) : runOption (optionCode f p) = p.eval (first f) evaluateOption parse := by
  funext x
  simp only [runOption, optionCode, compile_run, liftOptionProgram_eval, parse_encode_outer]

/-- All three output bits are canonically determined, before either decoder. -/
theorem optionCode_encoded {a r k fg cg : Nat} (f : Bounded (1+r) k fg)
    (p : OptionSyntax a r k cg) (x : Raw a r) :
    runBits (optionCode f p) x =
      encodeOutput ((p.eval (first f) evaluateOption parse x).map KESelectorCircuit.encodeOutput) := by
  unfold runBits optionCode
  rw [compile_eval_encoded, liftOptionProgram_eval]

/-- The actual three-bit NAND functions agree at the Option Bool iO switch,
including all invalid label vectors and legitimate inner `none` results. -/
theorem option_switched_equal_bits {a r k fg cg : Nat} (f : Bounded (1+r) k fg)
    (hseparated : ∀ r0 r1, first f false r0 ≠ first f true r1)
    (c : OptionCircuit a cg) (input mask : Bits a) (selected hidden : Fin a → Bits r) :
    runBits (optionCode f (.image c mask (switchedImages (first f) input selected hidden))) =
      runBits (optionCode (cg := cg) f (.guard (evaluateOption c input) (xorMask input mask) selected)) := by
  funext x
  rw [optionCode_encoded, optionCode_encoded]
  apply congrArg encodeOutput
  apply congrArg (Option.map KESelectorCircuit.encodeOutput)
  exact congrFun (switched_raw_verifier_eq parse (first f) hseparated
    (evaluateOption c) input mask selected hidden) x

abbrev OptionExecutable (a r k fg cg : Nat) :=
  {c : Executable a r k 2 fg cg // ∀ x, runBits c x =
    encodeOutput ((runOption c x).map KESelectorCircuit.encodeOutput)}

/-- Canonicality is generated by a proof of the actual compiled NAND graph. -/
def optionCompile {a r k fg cg : Nat} (f : Bounded (1+r) k fg)
    (p : OptionSyntax a r k cg) : OptionExecutable a r k fg cg :=
  ⟨optionCode f p, fun x => by rw [optionCode_run]; exact optionCode_encoded f p x⟩

/-- Requested Option Bool PaddedCompiler, with every obligation proved. -/
def optionCompiler {a r k fg cg : Nat} (f : Bounded (1+r) k fg) :
    PaddedCompiler (first f) (evaluateOption (a := a) (cg := cg)) parse
      (OptionExecutable a r k fg cg) (capacity a k 2 fg cg) where
  compile := optionCompile f
  run := fun c => runOption c.val
  size := fun c => size c.val
  correct := optionCode_run f
  padded p := executable_size (optionCode f p)

/-- Decoded equality on this concrete representation implies full NAND bit equality. -/
theorem option_run_eq_implies_bits {a r k fg cg : Nat}
    (p q : OptionExecutable a r k fg cg) (h : runOption p.val = runOption q.val) :
    runBits p.val = runBits q.val := by
  funext x
  rw [p.property x, q.property x, congrFun h x]

/-- The ordinary actual-output iO premise implies the nested Option interface. -/
theorem nandIO_implies_option_io {a r k fg cg : Nat} {Code : Type*} [Fintype Code]
    (obfuscate : Executable a r k 2 fg cg → FiniteRealLaw Code)
    (allowed : Test Code → Prop) (delta : ℝ) (hio : NandIOBound obfuscate allowed delta) :
    IOPrimitiveBound (fun c : OptionExecutable a r k fg cg => runOption c.val)
      (fun c => size c.val) (fun c => obfuscate c.val) allowed delta := by
  intro p q hs he
  exact hio p.val q.val hs (option_run_eq_implies_bits p q he)

/-- Option Bool garbling privacy for a genuine canonical-output NAND graph,
using full NAND-vector iO and explicit receiver reduction admissibility. -/
theorem option_privacy_from_nand_io {a r k fg cg : Nat} {Code : Type*} [Fintype Code]
    (f : Bounded (1+r) k fg)
    (obfuscate : Executable a r k 2 fg cg → FiniteRealLaw Code)
    (allowedReceiver : Fin a → Test (Bits k) → Prop) (allowedIO : Test Code → Prop)
    (rho delta : ℝ)
    (hreceiver : ∀ j, KernelComparison (allowedReceiver j) rho
      ((uniform (Bits r)).map (first f false)) ((uniform (Bits r)).map (first f true)))
    (hio : NandIOBound obfuscate allowedIO delta)
    (hseparated : ∀ r0 r1, first f false r0 ≠ first f true r1)
    (c : OptionCircuit a cg) (input : Bits a) (test : Test (View a (Bits r) Code))
    (hreceiverTest : ∀ j : Fin a, allowedReceiver j
      (ProductHybrid.challengeTest (uniform (Bits r)) (hiddenEncoder (first f) j.val) j
        (receiverTest (first f) (obfuscate ∘ optionCode f) c input test)))
    (hioTest : ∀ mask selected,
      allowedIO (codeTest (selectedLabels (xorMask input mask) selected) test)) :
    |(realLaw (first f) (obfuscate ∘ optionCode f) c input).kernelAcceptance test -
      (simulatorLaw (obfuscate ∘ optionCode f) (evaluateOption c input)).kernelAcceptance test|
      ≤ (a : ℝ)*rho+delta := by
  exact Garbling.privacy_bound (first f) evaluateOption parse (capacity a k 2 fg cg)
    (optionCompiler f) (fun c => obfuscate c.val) allowedReceiver allowedIO rho delta
    hreceiver (nandIO_implies_option_io obfuscate allowedIO delta hio) hseparated
    c input test hreceiverTest hioTest

/-- OT sender security supplies image separation for the Option Bool instantiation. -/
theorem option_privacy_from_ot_nand_io {a r k fg cg : Nat} {Code ST Response : Type*}
    [Fintype Code] [Fintype ST] [Nonempty ST] [Fintype Response]
    (f : Bounded (1+r) k fg) (ot : TwoMessageOT (Bits r) ST (Bits k) Response)
    (hfirst : ot.first = first f)
    (obfuscate : Executable a r k 2 fg cg → FiniteRealLaw Code)
    (allowedSender : (Response → Bool) → Prop)
    (allowedReceiver : Fin a → Test (Bits k) → Prop) (allowedIO : Test Code → Prop)
    (rhoSender rhoReceiver delta : ℝ)
    (hsender : ot.SenderBound allowedSender rhoSender) (hrhoSender : rhoSender < 1)
    (hdecoder : ∀ choice receiver, allowedSender (ot.decode choice receiver))
    (hreceiver : ∀ j, KernelComparison (allowedReceiver j) rhoReceiver
      ((uniform (Bits r)).map (first f false)) ((uniform (Bits r)).map (first f true)))
    (hio : NandIOBound obfuscate allowedIO delta)
    (c : OptionCircuit a cg) (input : Bits a) (test : Test (View a (Bits r) Code))
    (hreceiverTest : ∀ j : Fin a, allowedReceiver j
      (ProductHybrid.challengeTest (uniform (Bits r)) (hiddenEncoder (first f) j.val) j
        (receiverTest (first f) (obfuscate ∘ optionCode f) c input test)))
    (hioTest : ∀ mask selected,
      allowedIO (codeTest (selectedLabels (xorMask input mask) selected) test)) :
    |(realLaw (first f) (obfuscate ∘ optionCode f) c input).kernelAcceptance test -
      (simulatorLaw (obfuscate ∘ optionCode f) (evaluateOption c input)).kernelAcceptance test|
      ≤ (a : ℝ)*rhoReceiver+delta := by
  have hs := ot.first_messages_separated allowedSender rhoSender hsender hrhoSender hdecoder
  rw [hfirst] at hs
  exact option_privacy_from_nand_io f obfuscate allowedReceiver allowedIO rhoReceiver delta
    hreceiver hio hs c input test hreceiverTest hioTest

/-- The Option Bool functionality theorem uses the actual canonical compiler and
exact raw label serialization, with no caller-supplied parser or padding proof. -/
theorem option_honest_correct {a r k fg cg : Nat} {Code : Type*} [Fintype Code]
    (f : Bounded (1+r) k fg)
    (obfuscate : Executable a r k 2 fg cg → FiniteRealLaw Code)
    (execute : Code → Raw a r → Option (Option Bool))
    (hcorrect : IOPrimitiveCorrect runOption obfuscate execute)
    (c : OptionCircuit a cg) (input mask : Bits a) (tapes : Tapes a (Bits r)) (code : Code)
    (hsupport : 0 < (obfuscate (optionCode f
      (.image c mask (honestImages (first f) tapes)))).weight code) :
    execute code (encodeLabels (honestLabels input mask tapes)) = some (evaluateOption c input) := by
  apply Garbling.honest_obfuscated_correct (first f) evaluateOption parse encodeLabels parse_encode
    (capacity a k 2 fg cg) (optionCompiler f) (fun c => obfuscate c.val) execute
    (fun c => hcorrect c.val) c input mask tapes code hsupport

/-- Serializing the concrete three-output code preserves the nested result. -/
theorem option_description_correct {a r k fg cg : Nat} (f : Bounded (1+r) k fg)
    (p : OptionSyntax a r k cg) (x : Raw a r) :
    (runDescription (description (optionCode f p)) x).map KESelectorCircuit.parseOutput =
      p.eval (first f) evaluateOption parse x := by
  rw [description_run]
  exact congrFun (optionCode_run f p) x

/-- A successful inner `none` has acceptance bit true; it cannot be mistaken for rejection. -/
theorem inner_none_not_rejection :
    encodeOutput ((some (none : Option Bool)).map KESelectorCircuit.encodeOutput) ≠
      encodeOutput ((none : Option (Option Bool)).map KESelectorCircuit.encodeOutput) := by
  intro h
  have he := congrFun h 0
  change true = false at he
  cases he

end NuSeal.GarblingCircuit
