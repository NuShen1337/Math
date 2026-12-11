import Theoretical.Circuits.GarblingCircuitSecurity

/-!
# Standard full-output NAND iO implies concrete garbling privacy

Decoding Option values alone would identify noncanonical rejected payloads.
This bridge instead restricts the interface to actual code with canonical
output and derives the Option-level comparison from equality of the complete
NAND output vectors. Canonicality is proved for every compiler output.
-/
namespace NuSeal.GarblingCircuit
open NandArithmetic Garbling FiniteRealLaw

/-- Complete observable Boolean output, before any Option decoding. -/
def runBits {a r k o fg cg : Nat} (c : Executable a r k o fg cg) (x : Raw a r) : Bits (1+o) :=
  fun i => (c i).eval (pinned x)

/-- A refinement of explicit finite NAND syntax, with no additional runtime data. -/
abbrev CanonicalExecutable (a r k o fg cg : Nat) :=
  {c : Executable a r k o fg cg // ∀ x, runBits c x = encodeOutput (run c x)}

/-- Generated canonicality follows from the NAND semantic theorem. -/
def canonicalCompile {a r k o fg cg : Nat} (f : Bounded (1+r) k fg)
    (p : Syntax a r k o cg) : CanonicalExecutable a r k o fg cg :=
  ⟨compile f p, fun x => by
    rw [compile_run]
    exact compile_eval_encoded f p x⟩

/-- A fully constructed compiler on the canonical finite-code representation. -/
def canonicalCompiler {a r k o fg cg : Nat} (f : Bounded (1+r) k fg) :
    PaddedCompiler (first f) (evaluate (a := a) (o := o) (cg := cg)) parse
      (CanonicalExecutable a r k o fg cg) (capacity a k o fg cg) where
  compile := canonicalCompile f
  run := fun c => run c.val
  size := fun c => size c.val
  correct := compile_run f
  padded p := executable_size (compile f p)

/-- Standard equal-size, equal-full-Boolean-function primitive bound for the
actual vector of NAND codes. It does not ignore any rejected payload bits. -/
def NandIOBound {a r k o fg cg : Nat} {Code : Type*} [Fintype Code]
    (obfuscate : Executable a r k o fg cg → FiniteRealLaw Code)
    (allowed : Test Code → Prop) (delta : ℝ) : Prop :=
  ∀ p q, size p = size q → runBits p = runBits q →
    KernelComparison allowed delta (obfuscate p) (obfuscate q)

/-- On canonical code, decoded equality implies equality of every actual bit. -/
theorem canonical_run_eq_iff {a r k o fg cg : Nat}
    (p q : CanonicalExecutable a r k o fg cg) :
    run p.val = run q.val ↔ runBits p.val = runBits q.val := by
  constructor
  · intro h
    funext x
    rw [p.property x, q.property x, congrFun h x]
  · intro h
    funext x
    exact congrArg decodeOutput (congrFun h x)

/-- The abstract Option interface is justified from the full-output NAND primitive. -/
theorem nandIO_implies_canonical_io {a r k o fg cg : Nat} {Code : Type*} [Fintype Code]
    (obfuscate : Executable a r k o fg cg → FiniteRealLaw Code)
    (allowed : Test Code → Prop) (delta : ℝ)
    (hio : NandIOBound obfuscate allowed delta) :
    IOPrimitiveBound (fun c : CanonicalExecutable a r k o fg cg => run c.val)
      (fun c => size c.val) (fun c => obfuscate c.val) allowed delta := by
  intro p q hs he
  exact hio p.val q.val hs ((canonical_run_eq_iff p q).mp he)

/-- Finite garbling privacy from receiver security and genuine full-vector NAND iO.
Neither a padding/correctness certificate nor a decoded-function iO assumption
is required from the caller. Complete wrapper-test admissibility is still explicit. -/
theorem privacy_from_nand_io {a r k o fg cg : Nat} {Code : Type*} [Fintype Code]
    (f : Bounded (1+r) k fg)
    (obfuscate : Executable a r k o fg cg → FiniteRealLaw Code)
    (allowedReceiver : Fin a → Test (Bits k) → Prop) (allowedIO : Test Code → Prop)
    (rho delta : ℝ)
    (hreceiver : ∀ j, KernelComparison (allowedReceiver j) rho
      ((uniform (Bits r)).map (first f false)) ((uniform (Bits r)).map (first f true)))
    (hio : NandIOBound obfuscate allowedIO delta)
    (hseparated : ∀ r0 r1, first f false r0 ≠ first f true r1)
    (c : Bounded a o cg) (input : Bits a) (test : Test (View a (Bits r) Code))
    (hreceiverTest : ∀ j : Fin a, allowedReceiver j
      (ProductHybrid.challengeTest (uniform (Bits r)) (hiddenEncoder (first f) j.val) j
        (receiverTest (first f) (obfuscate ∘ compile f) c input test)))
    (hioTest : ∀ mask selected,
      allowedIO (codeTest (selectedLabels (xorMask input mask) selected) test)) :
    |(realLaw (first f) (obfuscate ∘ compile f) c input).kernelAcceptance test -
      (simulatorLaw (obfuscate ∘ compile f) (evaluate c input)).kernelAcceptance test|
      ≤ (a : ℝ)*rho+delta := by
  exact Garbling.privacy_bound (first f) evaluate parse (capacity a k o fg cg)
    (canonicalCompiler f) (fun c => obfuscate c.val) allowedReceiver allowedIO rho delta
    hreceiver (nandIO_implies_canonical_io obfuscate allowedIO delta hio) hseparated
    c input test hreceiverTest hioTest

/-- Sender OT security derives support separation; full NAND iO is used only
on circuits with identical canonical complete output vectors. -/
theorem privacy_from_ot_nand_io {a r k o fg cg : Nat} {Code ST Response : Type*}
    [Fintype Code] [Fintype ST] [Nonempty ST] [Fintype Response]
    (f : Bounded (1+r) k fg) (ot : TwoMessageOT (Bits r) ST (Bits k) Response)
    (hfirst : ot.first = first f)
    (obfuscate : Executable a r k o fg cg → FiniteRealLaw Code)
    (allowedSender : (Response → Bool) → Prop)
    (allowedReceiver : Fin a → Test (Bits k) → Prop) (allowedIO : Test Code → Prop)
    (rhoSender rhoReceiver delta : ℝ)
    (hsender : ot.SenderBound allowedSender rhoSender) (hrhoSender : rhoSender < 1)
    (hdecoder : ∀ choice receiver, allowedSender (ot.decode choice receiver))
    (hreceiver : ∀ j, KernelComparison (allowedReceiver j) rhoReceiver
      ((uniform (Bits r)).map (first f false)) ((uniform (Bits r)).map (first f true)))
    (hio : NandIOBound obfuscate allowedIO delta)
    (c : Bounded a o cg) (input : Bits a) (test : Test (View a (Bits r) Code))
    (hreceiverTest : ∀ j : Fin a, allowedReceiver j
      (ProductHybrid.challengeTest (uniform (Bits r)) (hiddenEncoder (first f) j.val) j
        (receiverTest (first f) (obfuscate ∘ compile f) c input test)))
    (hioTest : ∀ mask selected,
      allowedIO (codeTest (selectedLabels (xorMask input mask) selected) test)) :
    |(realLaw (first f) (obfuscate ∘ compile f) c input).kernelAcceptance test -
      (simulatorLaw (obfuscate ∘ compile f) (evaluate c input)).kernelAcceptance test|
      ≤ (a : ℝ)*rhoReceiver+delta := by
  have hs := ot.first_messages_separated allowedSender rhoSender hsender hrhoSender hdecoder
  rw [hfirst] at hs
  exact privacy_from_nand_io f obfuscate allowedReceiver allowedIO rhoReceiver delta hreceiver hio hs
    c input test hreceiverTest hioTest

end NuSeal.GarblingCircuit
