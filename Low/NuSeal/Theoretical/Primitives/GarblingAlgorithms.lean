import Theoretical.Primitives.GarblingFunctionality
import Theoretical.Transfer.CryptographicKernels

namespace NuSeal
open FiniteRealLaw

namespace Garbling

/-- A finite, explicit program syntax. `Circuit` is the public-topology circuit
representation supplied by the implementation, not an arbitrary semantic oracle.
The image constructor retains the original circuit; the guarded constructor
contains only its output value and the independently sampled selected labels. -/
inductive Program (a : Nat) (RT K Circuit Out : Type*) where
  | image (circuit : Circuit) (mask : Fin a → Bool) (images : Fin a → Bool → K)
  | guard (value : Out) (tags : Fin a → Bool) (selected : Fin a → RT)

/-- Total semantics includes the same raw-input parser on both constructors. -/
def Program.eval {a : Nat} {RT K Circuit Out Raw : Type*} [DecidableEq K]
    (first : Bool → RT → K) (evaluate : Circuit → (Fin a → Bool) → Out)
    (parse : Raw → Option (Labels a RT)) : Program a RT K Circuit Out → Raw → Option Out
  | .image circuit mask images => parseAndRun parse (imageVerifier first (evaluate circuit) mask images)
  | .guard value tags selected => parseAndRun parse (constantGuard first value tags selected)

/-- Explicit implementation obligation: serialize both syntactic programs to
executable circuits, preserve total semantics, and pad to the same PUBLIC
capacity. This interface does not assert that arbitrary semantic functions are
PPT or provide a serialization/resource certificate for free. -/
structure PaddedCompiler {a : Nat} {RT K Circuit Out Raw : Type*} [DecidableEq K]
    (first : Bool → RT → K) (evaluate : Circuit → (Fin a → Bool) → Out)
    (parse : Raw → Option (Labels a RT)) (Executable : Type*) (capacity : Nat) where
  compile : Program a RT K Circuit Out → Executable
  run : Executable → Raw → Option Out
  size : Executable → Nat
  correct : ∀ p, run (compile p) = p.eval first evaluate parse
  padded : ∀ p, size (compile p) = capacity

/-- The accepted finite iO primitive assumption is about equally sized
executable circuits computing the same total function. It quantifies only over
its declared, resource-bounded full tests. -/
def IOPrimitiveBound {Executable Raw Out Code : Type*} [Fintype Code]
    (run : Executable → Raw → Option Out) (size : Executable → Nat)
    (obfuscate : Executable → FiniteRealLaw Code)
    (allowed : Test Code → Prop) (delta : ℝ) : Prop :=
  ∀ p q, size p = size q → run p = run q →
    KernelComparison allowed delta (obfuscate p) (obfuscate q)

/-- Exact iO functionality, expressed on every code in its actual support. -/
def IOPrimitiveCorrect {Executable Raw Out Code : Type*} [Fintype Code]
    (run : Executable → Raw → Option Out) (obfuscate : Executable → FiniteRealLaw Code)
    (execute : Code → Raw → Option Out) : Prop :=
  ∀ p code, 0 < (obfuscate p).weight code → execute code = run p

abbrev Tapes (a : Nat) (RT : Type*) := Fin a → Bool → RT
abbrev Selected (a : Nat) (RT : Type*) := Fin a → RT
abbrev View (a : Nat) (RT Code : Type*) := Code × Labels a RT
abbrev Output (a : Nat) (RT Code : Type*) := Code × (Fin a → Bool → Bool × RT)

/-- Garble retains both labels for its caller; the adversary receives only the
selection defined by `selectView`. -/
def labelPairs {a : Nat} {RT : Type*} (mask : Fin a → Bool) (tapes : Tapes a RT) :
    Fin a → Bool → Bool × RT := fun i b => (Bool.xor b (mask i), tapes i b)

def selectView {a : Nat} {RT Code : Type*} (input : Fin a → Bool)
    (output : Output a RT Code) : View a RT Code :=
  (output.1, fun i => output.2 i (input i))

/-- Public selected labels are the tags and tapes, never the hidden tapes. -/
def selectedLabels {a : Nat} {RT : Type*} (tags : Fin a → Bool)
    (selected : Selected a RT) : Labels a RT := fun i => (tags i, selected i)

/-- Embed the receiver challenge as the unselected IMAGE. Its tape is never
required by the simulation and is not published. -/
def embedImages {a : Nat} {RT K : Type*} (first : Bool → RT → K)
    (input : Fin a → Bool) (selected : Selected a RT) (hiddenImages : Fin a → K) :
    Fin a → Bool → K :=
  fun i b => if b = input i then first false (selected i) else hiddenImages i

/-- Relabel each independently uniform pair of tapes into selected/hidden
order. This is a bona fide bijection, including when tape values collide. -/
def splitTapes {a : Nat} {RT : Type*} (input : Fin a → Bool) :
    Tapes a RT ≃ (Selected a RT × Selected a RT) where
  toFun tapes := (fun i => tapes i (input i), fun i => tapes i (!(input i)))
  invFun tapes := fun i b => if b = input i then tapes.1 i else tapes.2 i
  left_inv tapes := by
    funext i b
    cases h : input i <;> cases b <;> simp [h]
  right_inv tapes := by
    rcases tapes with ⟨selected, hidden⟩
    apply Prod.ext <;> funext i <;> cases h : input i <;> simp [h]

variable {a : Nat} {RT K Circuit Out Code : Type*}
  [Fintype RT] [Nonempty RT] [Fintype K] [Fintype Code]

/-- A concrete obfuscator call followed by publication of precisely the
selected labels. Obfuscation randomness is kept in the complete output law. -/
noncomputable def publish
    (obfuscate : Program a RT K Circuit Out → FiniteRealLaw Code)
    (program : Program a RT K Circuit Out) (labels : Labels a RT) :
    FiniteRealLaw (View a RT Code) := (obfuscate program).map (fun code => (code, labels))

/-- The actual §5 Garble public view: independent masks and a full table with
two receiver tapes per input; all honest images are choice-zero messages. -/
noncomputable def realLaw (first : Bool → RT → K)
    (obfuscate : Program a RT K Circuit Out → FiniteRealLaw Code)
    (circuit : Circuit) (input : Fin a → Bool) : FiniteRealLaw (View a RT Code) :=
  (uniform (Fin a → Bool)).bind fun mask =>
    (uniform (Tapes a RT)).bind fun tapes =>
      publish obfuscate (.image circuit mask (honestImages first tapes))
        (honestLabels input mask tapes)

/-- The full actual Garble output contains the obfuscated verifier and both
labels per input. The selected public law below is its exact pushforward. -/
noncomputable def garbleLaw (first : Bool → RT → K)
    (obfuscate : Program a RT K Circuit Out → FiniteRealLaw Code)
    (circuit : Circuit) : FiniteRealLaw (Output a RT Code) :=
  (uniform (Fin a → Bool)).bind fun mask =>
    (uniform (Tapes a RT)).bind fun tapes =>
      (obfuscate (.image circuit mask (honestImages first tapes))).map
        (fun code => (code, labelPairs mask tapes))

omit [Fintype K] in
/-- No hidden receiver tapes are present in the actual selected public view. -/
theorem garble_selected_eq_real (first : Bool → RT → K)
    (obfuscate : Program a RT K Circuit Out → FiniteRealLaw Code)
    (circuit : Circuit) (input : Fin a → Bool) :
    (garbleLaw first obfuscate circuit).map (selectView input) =
      realLaw first obfuscate circuit input := by
  apply eq_of_expect_eq
  intro f
  simp only [garbleLaw, realLaw, publish, expect_map, expect_bind]
  rfl

/-- Per-coordinate receiver encoders for all a+1 hybrids. -/
def hiddenEncoder (first : Bool → RT → K) (n : Nat) (i : Fin a) (tape : RT) : K :=
  first (decide (i.val < n)) tape

/-- The receiver reduction samples every other classical datum and invokes
actual obfuscation. Its input consists solely of images, not their tapes. -/
noncomputable def receiverView (first : Bool → RT → K)
    (obfuscate : Program a RT K Circuit Out → FiniteRealLaw Code)
    (circuit : Circuit) (input : Fin a → Bool) (images : Fin a → K) :
    FiniteRealLaw (View a RT Code) :=
  (uniform (Fin a → Bool)).bind fun mask =>
    (uniform (Selected a RT)).bind fun selected =>
      publish obfuscate (.image circuit mask (embedImages first input selected images))
        (selectedLabels (xorMask input mask) selected)

/-- All hybrid laws come from independent actual receiver tapes, with no
endpoint comparison assumed. -/
noncomputable def hybridLaw (first : Bool → RT → K)
    (obfuscate : Program a RT K Circuit Out → FiniteRealLaw Code)
    (circuit : Circuit) (input : Fin a → Bool) (n : Nat) :
    FiniteRealLaw (View a RT Code) :=
  (ProductHybrid.law (uniform RT) (hiddenEncoder first n)).bind
    (receiverView first obfuscate circuit input)

/-- A total simulator receiving only the public implementation/topology and
output value. It does not receive a circuit, an input, or a preimage of value. -/
noncomputable def simulatorLaw
    (obfuscate : Program a RT K Circuit Out → FiniteRealLaw Code)
    (value : Out) : FiniteRealLaw (View a RT Code) :=
  (uniform (Fin a → Bool)).bind fun tags =>
    (uniform (Selected a RT)).bind fun selected =>
      publish obfuscate (.guard value tags selected) (selectedLabels tags selected)

/-- The guard step before forgetting the real mask. -/
noncomputable def guardedLaw
    (obfuscate : Program a RT K Circuit Out → FiniteRealLaw Code)
    (value : Out) (input : Fin a → Bool) : FiniteRealLaw (View a RT Code) :=
  (uniform (Fin a → Bool)).bind fun mask =>
    (uniform (Selected a RT)).bind fun selected =>
      publish obfuscate (.guard value (xorMask input mask) selected)
        (selectedLabels (xorMask input mask) selected)

omit [Fintype K] in
/-- Exact full-law simulator equality, not just indistinguishability. -/
theorem guarded_eq_simulator
    (obfuscate : Program a RT K Circuit Out → FiniteRealLaw Code)
    (value : Out) (input : Fin a → Bool) :
    guardedLaw obfuscate value input = simulatorLaw obfuscate value := by
  apply eq_of_expect_eq
  intro f
  simp only [guardedLaw, simulatorLaw, expect_bind]
  exact uniform_xorMask_expect input (fun tags =>
    (uniform (Selected a RT)).expect fun selected =>
      (publish obfuscate (.guard value tags selected) (selectedLabels tags selected)).expect f)

/-- Uniform two-tape sampling is exactly independent selected and hidden tape
sampling after the explicit per-coordinate permutation. -/
theorem split_uniform (input : Fin a → Bool) :
    (uniform (Tapes a RT)).map (splitTapes input) =
      (uniform (Selected a RT)).joint (fun _ => uniform (Selected a RT)) := by
  rw [uniform_map_equiv, uniform_prod]

/-- Normalize the first hybrid back to the actual Garble algorithm. -/
theorem real_eq_hybrid_zero (first : Bool → RT → K)
    (obfuscate : Program a RT K Circuit Out → FiniteRealLaw Code)
    (circuit : Circuit) (input : Fin a → Bool) :
    realLaw first obfuscate circuit input = hybridLaw first obfuscate circuit input 0 := by
  apply eq_of_expect_eq
  intro f
  simp only [realLaw, hybridLaw, ProductHybrid.law, receiverView, expect_bind, expect_map]
  simp only [iid]
  rw [← uniform_pi]
  rw [expect_comm (uniform (Selected a RT)) (uniform (Fin a → Bool))]
  apply expect_congr
  intro mask
  let g : (Selected a RT × Selected a RT) → ℝ := fun tapes =>
    (publish obfuscate (.image circuit mask
      (embedImages first input tapes.1 (fun i => first false (tapes.2 i))))
      (selectedLabels (xorMask input mask) tapes.1)).expect f
  have hsplit := congrArg (fun law => law.expect g) (split_uniform (RT := RT) input)
  try dsimp only at hsplit
  rw [expect_map, expect_joint] at hsplit
  calc
    _ = (uniform (Tapes a RT)).expect (fun tapes => g (splitTapes input tapes)) := by
      apply expect_congr
      intro tapes
      have himages : honestImages first tapes = embedImages first input
          (fun i => tapes i (input i)) (fun i => first false (tapes i (!(input i)))) := by
        funext i b
        cases h : input i <;> cases b <;> simp [honestImages, embedImages, h]
      rw [himages]
      rfl
    _ = _ := hsplit
    _ = _ := by
      rw [expect_comm (uniform (Selected a RT)) (uniform (Selected a RT))]
      rfl

end Garbling
end NuSeal
