import Theoretical.Transfer.Quantum.QuantumOracleBackendFlatSequence
import Theoretical.Transfer.Quantum.QuantumOracleBackendFairBits

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! An ordinary finite two-stage adversary.  The second code receives exactly
the unnormalized private quantum state produced by the first code, within one
fresh call.  Ciphertext wires are outside the first code's classical bank.
The compiler below retains the two classical message bits while running A2;
it neither measures nor serializes the private quantum workspace. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace NuSeal.EncodedINDTwoStage
open EncodedOracleDAG FiniteRealLaw QuantumOracleBackend WrapperResources
open scoped BigOperators

structure Adversary («public» cipher : Nat) where
  privateWidth : Nat
  quantumExtra : Nat
  first : Code («public» + privateWidth) quantumExtra
  messages : Fin 2 → Fin («public» + privateWidth)
  second : Code ((«public» + privateWidth) + cipher) quantumExtra
  guess : Fin ((«public» + privateWidth) + cipher)

namespace Adversary
variable {p k : Nat} (A : Adversary p k)

def initial (pub : Bits p) : Configuration (p + A.privateWidth) A.quantumExtra :=
  ⟨Fin.append pub (fun _ => false), zeroState A.quantumExtra⟩

def receive (state : Configuration (p + A.privateWidth) A.quantumExtra)
    (cipher : Bits k) : Configuration ((p + A.privateWidth) + k) A.quantumExtra :=
  ⟨Fin.append state.classical cipher, state.quantum⟩

def message (state : Configuration (p + A.privateWidth) A.quantumExtra) (b : Bool) : Bool :=
  state.classical (A.messages (if b then 1 else 0))

def triple (m0 m1 guess : Bool) : Bits 3 := ![m0, m1, guess]

/-- Full continuation expectation, retaining the exact prefix amplitude. -/
def continuation (state : Configuration (p + A.privateWidth) A.quantumExtra)
    (cipher : Bits k) (test : Bits 3 → ℝ) : ℝ :=
  A.second.expectClassical (A.receive state cipher) (fun memory =>
    test (triple (A.message state false) (A.message state true) (memory A.guess)))

abbrev width := (p+k)+(A.privateWidth+2)

def publicWire : Fin p → Fin A.width := fun i => (i.castAdd k).castAdd (A.privateWidth+2)
def cipherWire : Fin k → Fin A.width := fun i => (i.natAdd p).castAdd (A.privateWidth+2)
def privateWire : Fin A.privateWidth → Fin A.width :=
  fun i => (i.castAdd 2).natAdd (p+k)
def savedWire : Fin 2 ↪ Fin A.width where
  toFun i := (i.natAdd A.privateWidth).natAdd (p+k)
  inj' := by intro i j h; apply Fin.ext; have := congrArg Fin.val h; simp only [Fin.val_natAdd] at this; omega

def firstWire : Fin (p+A.privateWidth) ↪ Fin A.width where
  toFun := Fin.addCases A.publicWire A.privateWire
  inj' := by
    intro i j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
      refine Fin.addCases (fun b => ?_) (fun b => ?_) j <;>
      intro h <;> simp only [Fin.addCases_left, Fin.addCases_right, publicWire, privateWire] at h ⊢
    all_goals apply Fin.ext; have hv := congrArg Fin.val h
    all_goals simp only [Fin.val_castAdd, Fin.val_natAdd] at hv ⊢; omega

def secondWire : Fin ((p+A.privateWidth)+k) ↪ Fin A.width where
  toFun := Fin.addCases A.firstWire A.cipherWire
  inj' := by
    intro i j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
      refine Fin.addCases (fun b => ?_) (fun b => ?_) j <;>
      intro h <;> simp only [Fin.addCases_left, Fin.addCases_right] at h ⊢
    · exact congrArg (Fin.castAdd k) (A.firstWire.injective h)
    · revert h
      refine Fin.addCases (fun a => ?_) (fun a => ?_) a <;>
        intro h <;> simp only [firstWire, Function.Embedding.coeFn_mk, Fin.addCases_left, Fin.addCases_right,
          publicWire, privateWire, cipherWire] at h
      all_goals have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
    · revert h
      refine Fin.addCases (fun b => ?_) (fun b => ?_) b <;>
        intro h <;> simp only [firstWire, Function.Embedding.coeFn_mk, Fin.addCases_left, Fin.addCases_right,
          publicWire, privateWire, cipherWire] at h
      all_goals have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
    · apply Fin.ext; have hv := congrArg Fin.val h
      simp only [cipherWire, Fin.val_castAdd, Fin.val_natAdd] at hv ⊢; omega

theorem saved_first_disjoint (i : Fin 2) (j : Fin (p+A.privateWidth)) :
    A.savedWire i ≠ A.firstWire j := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    intro h <;> have hv := congrArg Fin.val h <;>
    simp only [savedWire, firstWire, Function.Embedding.coeFn_mk, Fin.addCases_left,
      Fin.addCases_right, publicWire, privateWire, Fin.val_castAdd, Fin.val_natAdd] at hv <;> omega

theorem saved_second_disjoint (i : Fin 2) (j : Fin ((p+A.privateWidth)+k)) :
    A.savedWire i ≠ A.secondWire j := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa only [secondWire, Function.Embedding.coeFn_mk, Fin.addCases_left] using A.saved_first_disjoint i j
  · intro h
    have hv := congrArg Fin.val h
    simp only [savedWire, secondWire, Function.Embedding.coeFn_mk, Fin.addCases_right,
      cipherWire, Fin.val_castAdd, Fin.val_natAdd] at hv
    omega

theorem cipher_first_disjoint (i : Fin k) (j : Fin (p+A.privateWidth)) :
    A.cipherWire i ≠ A.firstWire j := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    intro h <;> have hv := congrArg Fin.val h <;>
    simp only [firstWire, Function.Embedding.coeFn_mk, Fin.addCases_left,
      Fin.addCases_right, publicWire, privateWire, cipherWire,
      Fin.val_castAdd, Fin.val_natAdd] at hv <;> omega

def firstCode : Code A.width A.quantumExtra :=
  A.first.relabel A.firstWire (Function.Embedding.refl _)
def secondCode : Code A.width A.quantumExtra :=
  A.second.relabel A.secondWire (Function.Embedding.refl _)
def saveCode : Code A.width A.quantumExtra :=
  Routing.copyRegister (fun i => A.firstWire (A.messages i)) A.savedWire

def raw : Primitive (p+k) 3 where
  classicalPrivate := A.privateWidth+2
  quantumExtra := A.quantumExtra
  code := A.firstCode.append (A.saveCode.append A.secondCode)
  output := ![A.savedWire 0, A.savedWire 1, A.secondWire A.guess]

theorem raw_code_length : A.raw.code.length = A.first.length+4+A.second.length := by
  simp [raw, firstCode, saveCode, secondCode, Nat.add_assoc]

end Adversary

namespace SharedRegister
variable {c C q : Nat}

theorem restrict_instruction (wire : Fin c ↪ Fin C) (i : Instruction c q)
    (s : Configuration C q) (b : Bool) :
    Routing.restrict wire ((i.relabel wire (Function.Embedding.refl _)).branch s b) =
      i.branch (Routing.restrict wire s) b := by
  simp only [Instruction.relabel, Instruction.branch,
    Guard.eval_relabel wire (Routing.restrict wire s).classical s.classical (fun _ => rfl)]
  split
  · exact Routing.restrict_operation_branch wire i.operation s b
  · exact Routing.restrict_deterministicBranch wire s b

theorem restrict_run (wire : Fin c ↪ Fin C) (code : Code c q)
    (s : Configuration C q) (path : code.Trace) :
    Routing.restrict wire ((code.relabel wire (Function.Embedding.refl _)).run s
      (code.traceRelabelEquiv wire (Function.Embedding.refl _) path)) =
      code.run (Routing.restrict wire s) path := by
  induction code generalizing s with
  | nil => rfl
  | cons i code ih =>
    change Routing.restrict wire ((code.relabel wire (Function.Embedding.refl _)).run
      ((i.relabel wire (Function.Embedding.refl _)).branch s path.1)
      (code.traceRelabelEquiv wire (Function.Embedding.refl _) path.2)) = _
    rw [ih, restrict_instruction]
    rfl

theorem expect_relabel (wire : Fin c ↪ Fin C) (code : Code c q)
    (s : Configuration C q) (test : Bits c → ℝ) :
    (code.relabel wire (Function.Embedding.refl _)).expectClassical s
      (fun mem => test (fun i => mem (wire i))) =
      code.expectClassical (Routing.restrict wire s) test := by
  unfold Code.expectClassical Code.expectOutput
  rw [← Equiv.sum_comp (code.traceRelabelEquiv wire (Function.Embedding.refl _))]
  apply Finset.sum_congr rfl
  intro path _
  have h := restrict_run wire code s path
  have hq := congrArg Configuration.quantum h
  have hc := congrArg Configuration.classical h
  change mass _ * test _ = _
  exact congrArg (fun st : Configuration c q => mass st.quantum * test st.classical) h

end SharedRegister
end NuSeal.EncodedINDTwoStage
