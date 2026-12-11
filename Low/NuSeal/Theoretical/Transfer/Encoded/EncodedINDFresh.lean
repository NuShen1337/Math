import Theoretical.Transfer.Encoded.EncodedINDTwoStage

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! Exact full-trace semantics of the shared-workspace two-stage compiler. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedINDTwoStage
open EncodedOracleDAG FiniteRealLaw QuantumOracleBackend WrapperResources
open scoped BigOperators
namespace Adversary
variable {p k : Nat} (A : Adversary p k)

theorem raw_initial_first (pub : Bits p) (cipher : Bits k) :
    Routing.restrict A.firstWire (A.raw.initial (Fin.append pub cipher)) = A.initial pub := by
  change Configuration.mk _ _ = Configuration.mk _ _
  apply congrArg₂ Configuration.mk
  · funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [firstWire, Function.Embedding.coeFn_mk, Fin.addCases_left, publicWire]
      change Fin.append (Fin.append pub cipher) (fun _ : Fin (A.privateWidth+2) => false)
        ((i.castAdd k).castAdd (A.privateWidth+2)) = _
      rw [Fin.append_left, Fin.append_left]
      exact (Fin.append_left pub (fun _ : Fin A.privateWidth => false) i).symm
    · simp only [firstWire, Function.Embedding.coeFn_mk, Fin.addCases_right, privateWire]
      change Fin.append (Fin.append pub cipher) (fun _ : Fin (A.privateWidth+2) => false)
        ((i.castAdd 2).natAdd (p+k)) = _
      rw [Fin.append_right]
      exact (Fin.append_right pub (fun _ : Fin A.privateWidth => false) i).symm
  · rfl

def afterFirst (pub : Bits p) (cipher : Bits k) (path : A.first.Trace) :
    Configuration A.width A.quantumExtra :=
  A.firstCode.run (A.raw.initial (Fin.append pub cipher))
    (A.first.traceRelabelEquiv A.firstWire (Function.Embedding.refl _) path)

theorem afterFirst_restrict (pub : Bits p) (cipher : Bits k) (path : A.first.Trace) :
    Routing.restrict A.firstWire (A.afterFirst pub cipher path) =
      A.first.run (A.initial pub) path := by
  simp only [afterFirst, firstCode]
  rw [SharedRegister.restrict_run, raw_initial_first]

theorem afterFirst_cipher (pub : Bits p) (cipher : Bits k)
    (path : A.first.Trace) (i : Fin k) :
    (A.afterFirst pub cipher path).classical (A.cipherWire i) = cipher i := by
  simp only [afterFirst, firstCode]
  rw [Code.relabel_outside]
  · change Fin.append (Fin.append pub cipher) (fun _ : Fin (A.privateWidth+2) => false)
      ((i.natAdd p).castAdd (A.privateWidth+2)) = cipher i
    rw [Fin.append_left, Fin.append_right]
  · exact A.cipher_first_disjoint i

def afterSave (pub : Bits p) (cipher : Bits k) (path : A.first.Trace) :
    Configuration A.width A.quantumExtra :=
  Routing.copyRegisterState (fun i => A.firstWire (A.messages i)) A.savedWire
    (A.afterFirst pub cipher path)

theorem afterSave_saved (pub : Bits p) (cipher : Bits k)
    (path : A.first.Trace) (i : Fin 2) :
    (A.afterSave pub cipher path).classical (A.savedWire i) =
      (A.first.run (A.initial pub) path).classical (A.messages i) := by
  rw [afterSave, Routing.copyRegisterState_classical_destination]
  · exact congrFun (congrArg Configuration.classical (A.afterFirst_restrict pub cipher path))
      (A.messages i)
  · intro i j
    exact (A.saved_first_disjoint j (A.messages i)).symm

theorem afterSave_restrict (pub : Bits p) (cipher : Bits k) (path : A.first.Trace) :
    Routing.restrict A.secondWire (A.afterSave pub cipher path) =
      A.receive (A.first.run (A.initial pub) path) cipher := by
  have hf := A.afterFirst_restrict pub cipher path
  have hq := congrArg Configuration.quantum hf
  change Configuration.mk _ _ = Configuration.mk _ _
  apply congrArg₂ Configuration.mk
  · funext i
    change (Routing.copyRegisterState _ _ _).classical (A.secondWire i) = _
    rw [Routing.copyRegisterState_classical_other]
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [secondWire, Function.Embedding.coeFn_mk, Fin.addCases_left,
          Fin.append_left, Routing.restrict] using
          congrFun (congrArg Configuration.classical hf) j
      · simpa only [secondWire, Function.Embedding.coeFn_mk, Fin.addCases_right,
          receive, Fin.append_right] using A.afterFirst_cipher pub cipher path j
    · intro j
      exact (A.saved_second_disjoint j i).symm
  · exact hq

theorem secondCode_expect (pub : Bits p) (cipher : Bits k) (path : A.first.Trace)
    (test : Bits 3 → ℝ) :
    A.secondCode.expectOutput (A.afterSave pub cipher path)
      (fun s => test (A.raw.readOutput s)) =
      A.continuation (A.first.run (A.initial pub) path) cipher test := by
  let s := A.afterSave pub cipher path
  let state := A.first.run (A.initial pub) path
  have hc : A.secondCode.expectOutput s (fun t => test (A.raw.readOutput t)) =
      A.secondCode.expectClassical s (fun mem =>
        test (triple (A.message state false) (A.message state true)
          (mem (A.secondWire A.guess)))) := by
    apply Code.expectOutput_congr
    intro trace
    obtain ⟨t, rfl⟩ := (A.second.traceRelabelEquiv A.secondWire
      (Function.Embedding.refl _)).surjective trace
    have hsave (i : Fin 2) :
        (A.secondCode.run s (A.second.traceRelabelEquiv A.secondWire
          (Function.Embedding.refl _) t)).classical (A.savedWire i) =
          state.classical (A.messages i) := by
      simp only [secondCode]
      rw [Code.relabel_outside]
      · exact A.afterSave_saved pub cipher path i
      · exact A.saved_second_disjoint i
    congr 1
    funext i
    fin_cases i <;> simp [raw, Primitive.readOutput, triple, message, hsave]
  rw [hc]
  change (A.second.relabel A.secondWire (Function.Embedding.refl _)).expectClassical s
    (fun mem => (fun small => test (triple (A.message state false)
      (A.message state true) (small A.guess))) (fun i => mem (A.secondWire i))) = _
  have hh := SharedRegister.expect_relabel A.secondWire A.second s
    (fun small => test (triple (A.message state false)
      (A.message state true) (small A.guess)))
  rw [show Routing.restrict A.secondWire s = A.receive state cipher from
    A.afterSave_restrict pub cipher path] at hh
  exact hh

/-- The prefix trace is summed exactly once. Its quantum amplitude is the
actual input to A2, so its Born mass is not multiplied a second time. -/
theorem raw_law_expect (pub : Bits p) (cipher : Bits k) (test : Bits 3 → ℝ) :
    (A.raw.law (Fin.append pub cipher)).expect test =
      ∑ path : A.first.Trace,
        A.continuation (A.first.run (A.initial pub) path) cipher test := by
  rw [Primitive.law_expectOutput]
  change (A.firstCode.append (A.saveCode.append A.secondCode)).expectOutput
    (A.raw.initial (Fin.append pub cipher)) _ = _
  rw [Code.expectOutput_append]
  refine (Equiv.sum_comp (A.first.traceRelabelEquiv A.firstWire (Function.Embedding.refl _))
    (fun path => (A.saveCode.append A.secondCode).expectOutput
      (A.firstCode.run (A.raw.initial (Fin.append pub cipher)) path)
      (fun s => test (A.raw.readOutput s)))).symm.trans ?_
  apply Finset.sum_congr rfl
  intro path _
  rw [saveCode, Routing.copyRegister_append_expectOutput]
  exact A.secondCode_expect pub cipher path test

def Polynomial {p k : Nat → Nat} (A : ∀ N, Adversary (p N) (k N)) : Prop :=
  PolynomiallyBounded p ∧ PolynomiallyBounded k ∧
  PolynomiallyBounded (fun N => (A N).privateWidth) ∧
  PolynomiallyBounded (fun N => (A N).quantumExtra) ∧
  PolynomiallyBounded (fun N => (A N).first.length) ∧
  PolynomiallyBounded (fun N => (A N).second.length)

/-- Includes actual code literals, bounded operands, initialization and discard. -/
theorem raw_polynomial {p k : Nat → Nat} (A : ∀ N, Adversary (p N) (k N))
    (h : Polynomial A) : PolynomialFamily (fun N => (A N).raw) := by
  apply polynomialFamily_of_dimensions
  · exact polynomiallyBounded_add h.1 h.2.1
  · exact polynomiallyBounded_const 3
  · exact polynomiallyBounded_add h.2.2.1 (polynomiallyBounded_const 2)
  · exact h.2.2.2.1
  · simpa only [raw_code_length] using polynomiallyBounded_add
      (polynomiallyBounded_add h.2.2.2.2.1 (polynomiallyBounded_const 4)) h.2.2.2.2.2

end Adversary
end NuSeal.EncodedINDTwoStage

#print axioms NuSeal.EncodedINDTwoStage.Adversary.raw_law_expect
#print axioms NuSeal.EncodedINDTwoStage.Adversary.raw_polynomial
