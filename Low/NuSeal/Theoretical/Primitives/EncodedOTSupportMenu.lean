import Theoretical.Circuits.EncodedOracleDAGBundle
import Theoretical.Circuits.EncodedOracleDAGPrimitives
import Theoretical.Circuits.EncodedOracleDAGNand
import Theoretical.Transfer.Quantum.QuantumOracleBackendFlatBudget
import Theoretical.Source.SourceProgramSerializationCount
import Theoretical.Primitives.OTSupportDecisionMap

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-! A fixed, complete menu receiver built from finite code. Reduction maps are
actual NAND graphs; solver sites contain actual finite quantum programs. Every
coordinate is sampled once, then the returned presence bits are ORed by NANDs.
There is no good-index test, semantic-kernel primitive, or law/admission field.
The external Karp map and its size bound remain separate obligations. -/
noncomputable section
namespace NuSeal.EncodedOTSupportMenu
open EncodedOracleDAG FiniteRealLaw
open scoped BigOperators

variable {count keyWidth : Nat} (inputWidth answerWidth : Fin count → Nat)

def signature : Signature where
  Op := Fin count
  finite := inferInstance
  inputArity := inputWidth
  outputArity i := answerWidth i+1

abbrev Implementation := QuantumOracleBackend.Implementation (signature inputWidth answerWidth)

def flag {a : Nat} (packet : Bits (a+1)) : Bool := packet (Fin.last a)

/-- The input is mapped to ordinary source bits before the fresh finite call. -/
def coordinate (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i))
    (i : Fin count) : Circuit (signature inputWidth answerWidth) keyWidth 1 :=
  ((Circuit.ofNand (reduce i)).comp
    (Circuit.oracle (σ := signature inputWidth answerWidth) i)).mapOutput
    (fun _ => Fin.last (answerWidth i))

theorem coordinate_law (impl : Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i))
    (i : Fin count) (key : Bits keyWidth) :
    (coordinate inputWidth answerWidth reduce i).eval (QuantumOracleBackend.semantics impl) key =
      ((impl i).law ((reduce i).eval key)).map (fun packet _ => flag packet) := by
  apply eq_of_expect_eq
  intro test
  simp [coordinate, Circuit.eval_comp, Circuit.eval_ofNand,
    expect_bind, expect_map, expect_pure, QuantumOracleBackend.semantics,
    flag, Function.comp_def]

/-- A literal zero wire makes the empty menu reject as well. -/
def appendZero {σ : Signature} (n : Nat) : Circuit σ n (n+1) :=
  ⟨n+1, .const (.inputs n) false, id⟩

@[simp] theorem appendZero_law {σ : Signature} (sem : Semantics σ)
    (n : Nat) (x : Bits n) :
    (appendZero n).eval sem x = pure (appendBit x false) := by
  simp [appendZero, Circuit.eval, Program.eval, law_map_pure]

def orNand (n : Nat) : NandArithmetic.Circuit (n+1) 1 :=
  SourceProgramSerialization.anyCircuit (Fin.last n)
    (fun i : Fin n => NandArithmetic.Circuit.select (fun _ => i.castSucc))

@[simp] theorem orNand_eval (n : Nat) (x : Bits n) :
    (orNand n).eval (appendBit x false) = fun _ => OTSupportReduction.menuOr x := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  apply Bool.eq_iff_iff.mpr
  rw [orNand, SourceProgramSerialization.anyCircuit_eval _ _ _ (appendBit_new x false),
    OTSupportReduction.menuOr_iff]
  simp [NandArithmetic.Circuit.eval_select]

@[simp] theorem orNand_gates (n : Nat) : (orNand n).gates = 3*n := by
  simp [orNand]

def orCircuit {σ : Signature} (n : Nat) : Circuit σ n 1 :=
  (appendZero n).comp (Circuit.ofNand (orNand n))

@[simp] theorem orCircuit_law {σ : Signature} (sem : Semantics σ)
    (n : Nat) (x : Bits n) :
    (orCircuit n).eval sem x = FiniteRealLaw.pure (fun _ => OTSupportReduction.menuOr x) := by
  rw [orCircuit, Circuit.eval_comp, appendZero_law, FiniteRealLaw.pure_bind,
    Circuit.eval_ofNand, orNand_eval]

/-- All entries are retained, in the fixed finite order. -/
def bundle (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) :
    Circuit (signature inputWidth answerWidth) keyWidth count :=
  (Circuit.bundleCount (coordinate inputWidth answerWidth reduce)).mapOutput
    (fun i => finProdFinEquiv (i, (0 : Fin 1)))

noncomputable def freshRun (impl : Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) (key : Bits keyWidth) :
    FiniteRealLaw (Bits count) :=
  OTSupportReduction.freshMenuRun (fun i => (reduce i).eval key)
    (fun i => (impl i).law) (fun _ _ => flag)

theorem bundle_law (impl : Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) (key : Bits keyWidth) :
    (bundle inputWidth answerWidth reduce).eval (QuantumOracleBackend.semantics impl) key =
      freshRun inputWidth answerWidth impl reduce key := by
  rw [bundle, Circuit.eval_mapOutput, Circuit.eval_bundleCount]
  have heq : (fun ys : Fin count → Bits 1 =>
      Circuit.flattenBundle ys ∘ (fun i => finProdFinEquiv (i,(0 : Fin 1)))) =
      (fun ys i => ys i 0) := by
    funext ys i
    simp
  rw [law_map_map, heq]
  rw [independent_map (fun i => (coordinate inputWidth answerWidth reduce i).eval
    (QuantumOracleBackend.semantics impl) key) (fun _ ys => ys 0)]
  unfold freshRun OTSupportReduction.freshMenuRun
  congr 1
  funext i
  rw [coordinate_law, law_map_map]
  rfl

def receiver (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) :
    Circuit (signature inputWidth answerWidth) keyWidth 1 :=
  (bundle inputWidth answerWidth reduce).comp (orCircuit count)

def compile (impl : Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) :=
  QuantumOracleBackend.flatCompile impl (receiver inputWidth answerWidth reduce)

/-- Full pointwise output law of the actual finite instruction list, including
empty menus and arbitrary failure packets. -/
theorem compile_law (impl : Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) (key : Bits keyWidth) :
    (compile inputWidth answerWidth impl reduce).law key =
      (freshRun inputWidth answerWidth impl reduce key).map
        (fun bits _ => OTSupportReduction.menuOr bits) := by
  rw [compile, QuantumOracleBackend.flatCompile_law, receiver, Circuit.eval_comp,
    bundle_law]
  apply eq_of_expect_eq
  intro test
  simp [expect_bind, orCircuit_law, expect_pure, expect_map]

theorem compile_acceptance (impl : Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) (key : Bits keyWidth) :
    ((compile inputWidth answerWidth impl reduce).law key).testAcceptance (fun bits => bits 0) =
      (freshRun inputWidth answerWidth impl reduce key).testAcceptance OTSupportReduction.menuOr := by
  rw [compile_law]
  exact prob_map _ _ _

noncomputable def compiledAcceptance {RT : Type*} [Fintype RT]
    (tapeLaw : FiniteRealLaw RT) (first : Bool → RT → Bits keyWidth)
    (impl : Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) (choice : Bool) : ℝ :=
  tapeLaw.expect (fun tape =>
    ((compile inputWidth answerWidth impl reduce).law (first choice tape)).testAcceptance
      (fun bits => bits 0))

noncomputable def compiledGap {RT : Type*} [Fintype RT]
    (tapeLaw : FiniteRealLaw RT) (first : Bool → RT → Bits keyWidth)
    (impl : Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) : ℝ :=
  compiledAcceptance inputWidth answerWidth tapeLaw first impl reduce false -
    compiledAcceptance inputWidth answerWidth tapeLaw first impl reduce true

theorem compiledAcceptance_eq_menu {RT : Type*} [Fintype RT]
    (tapeLaw : FiniteRealLaw RT) (first : Bool → RT → Bits keyWidth)
    (impl : Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) (choice : Bool) :
    compiledAcceptance inputWidth answerWidth tapeLaw first impl reduce choice =
      OTSupportReduction.menuAcceptance tapeLaw first
        (freshRun inputWidth answerWidth impl reduce) choice := by
  rw [OTSupportReduction.menuAcceptance_eq_expect]
  unfold compiledAcceptance
  exact tapeLaw.expect_congr (fun tape => compile_acceptance inputWidth answerWidth impl reduce _)

theorem compiledGap_eq_menu {RT : Type*} [Fintype RT]
    (tapeLaw : FiniteRealLaw RT) (first : Bool → RT → Bits keyWidth)
    (impl : Implementation inputWidth answerWidth)
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) :
    compiledGap inputWidth answerWidth tapeLaw first impl reduce =
      OTSupportReduction.menuGap tapeLaw first (freshRun inputWidth answerWidth impl reduce) := by
  simp only [compiledGap, compiledAcceptance_eq_menu, OTSupportReduction.menuGap]

@[simp] theorem coordinate_constants
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) (i : Fin count) :
    (coordinate inputWidth answerWidth reduce i).program.constants = 1 := by
  simp [coordinate, Circuit.mapOutput, Circuit.ofNand]

@[simp] theorem coordinate_gates
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) (i : Fin count) :
    (coordinate inputWidth answerWidth reduce i).program.gates = (reduce i).gates := by
  simp [coordinate, Circuit.mapOutput, Circuit.ofNand, NandArithmetic.Circuit.gates]

@[simp] theorem coordinate_calls
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) (i : Fin count) :
    (coordinate inputWidth answerWidth reduce i).program.calls = 1 := by
  simp [coordinate, Circuit.mapOutput, Circuit.ofNand]

@[simp] theorem coordinate_oracleCost
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i))
    (price : Fin count → Nat) (i : Fin count) :
    (coordinate inputWidth answerWidth reduce i).program.oracleCost price = price i := by
  simp [coordinate, Circuit.mapOutput, Circuit.ofNand]

@[simp] theorem receiver_constants
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) :
    (receiver inputWidth answerWidth reduce).program.constants = count+1 := by
  simp [receiver, bundle, Circuit.mapOutput, orCircuit, appendZero,
    Circuit.ofNand, Program.constants]

@[simp] theorem receiver_gates
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) :
    (receiver inputWidth answerWidth reduce).program.gates = (∑ i, (reduce i).gates)+3*count := by
  simp only [receiver, Circuit.gates_comp, bundle, Circuit.mapOutput,
    Circuit.gates_bundleCount, coordinate_gates, orCircuit, appendZero,
    Program.gates, Circuit.ofNand, Program.gates_ofNand, Nat.zero_add]
  rw [show (orNand count).program.gates = 3*count from orNand_gates count]

@[simp] theorem receiver_calls
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) :
    (receiver inputWidth answerWidth reduce).program.calls = count := by
  simp [receiver, bundle, Circuit.mapOutput, orCircuit, appendZero,
    Circuit.ofNand, Program.calls]

@[simp] theorem receiver_oracleCost
    (reduce : ∀ i, NandArithmetic.Circuit keyWidth (inputWidth i)) (price : Fin count → Nat) :
    (receiver inputWidth answerWidth reduce).program.oracleCost price = ∑ i, price i := by
  simp [receiver, bundle, Circuit.mapOutput, orCircuit, appendZero,
    Circuit.ofNand, Program.oracleCost]

end NuSeal.EncodedOTSupportMenu

#print axioms NuSeal.EncodedOTSupportMenu.coordinate_law
#print axioms NuSeal.EncodedOTSupportMenu.bundle_law
#print axioms NuSeal.EncodedOTSupportMenu.compile_law
#print axioms NuSeal.EncodedOTSupportMenu.compile_acceptance
#print axioms NuSeal.EncodedOTSupportMenu.compiledGap_eq_menu
#print axioms NuSeal.EncodedOTSupportMenu.receiver_constants
#print axioms NuSeal.EncodedOTSupportMenu.receiver_gates
#print axioms NuSeal.EncodedOTSupportMenu.receiver_calls
#print axioms NuSeal.EncodedOTSupportMenu.receiver_oracleCost
