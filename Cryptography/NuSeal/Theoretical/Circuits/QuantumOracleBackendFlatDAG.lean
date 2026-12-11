import Theoretical.Transfer.Quantum.QuantumOracleBackendFlatSequence
import Theoretical.Transfer.Quantum.QuantumOracleBackendFlatSite
import Theoretical.Transfer.Quantum.QuantumOracleBackendComposition

set_option backward.isDefEq.respectTransparency false

/-!
# Flattening complete oracle DAGs to the fixed finite instruction alphabet

Identity uses no instructions; a constant and a NAND each use one instruction.
Sequential composition copies ordinary wire values with actual NAND code and
reserves disjoint quantum banks. Oracle sites are compiled to finite guarded
code. Resources below are measured from the resulting single primitive.
-/
namespace NuSeal.QuantumOracleBackend
open EncodedOracleDAG FiniteRealLaw WrapperResources
open scoped BigOperators

def flatIdentity (n : Nat) : Primitive n n where
  classicalPrivate := 0
  quantumExtra := 0
  code := .nil
  output i := i.castAdd 0

theorem flatIdentity_law (n : Nat) (x : Bits n) :
    (flatIdentity n).law x = pure x := by
  apply eq_of_expect_eq
  intro test
  rw [Primitive.law_expectOutput, expect_pure]
  simp [flatIdentity, Primitive.initial]
  change test (fun i => Fin.append x (fun _ : Fin 0 => false) (i.castAdd 0)) = test x
  congr 1
  funext i
  exact Fin.append_left _ _ _

def flatAppendConstant (w : Nat) (bit : Bool) : Primitive w (w + 1) where
  classicalPrivate := 1
  quantumExtra := 0
  code := .cons ⟨.always, .set (Fin.last w) bit⟩ .nil
  output i := i

def flatAppendNand {w : Nat} (left right : Fin w) : Primitive w (w + 1) where
  classicalPrivate := 1
  quantumExtra := 0
  code := .cons ⟨.always, .nand left.castSucc right.castSucc (Fin.last w)⟩ .nil
  output i := i

theorem update_initial_last {w : Nat} (x : Bits w) (bit : Bool) :
    Function.update (Fin.append x (fun _ : Fin 1 => false)) (Fin.last w) bit =
      appendBit x bit := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · rw [Function.update_of_ne (Fin.castSucc_ne_last j), appendBit_old]
    exact Fin.append_left _ _ _

theorem flatAppendConstant_law (w : Nat) (bit : Bool) (x : Bits w) :
    (flatAppendConstant w bit).law x = pure (appendBit x bit) := by
  apply eq_of_expect_eq
  intro test
  rw [Primitive.law_expectOutput, expect_pure]
  simp [flatAppendConstant, Code.expectOutput_cons,
    Primitive.initial, Instruction.branch, Guard.eval,
    Operation.branch, deterministicBranch, Configuration.zeroBranch, update_initial_last]
  rfl

theorem flatAppendNand_law {w : Nat} (left right : Fin w) (x : Bits w) :
    (flatAppendNand left right).law x = pure (appendBit x (!(x left && x right))) := by
  apply eq_of_expect_eq
  intro test
  rw [Primitive.law_expectOutput, expect_pure]
  have hl : Fin.append x (fun _ : Fin 1 => false) left.castSucc = x left :=
    Fin.append_left _ _ _
  have hr : Fin.append x (fun _ : Fin 1 => false) right.castSucc = x right :=
    Fin.append_left _ _ _
  simp [flatAppendNand, Code.expectOutput_cons,
    Primitive.initial, Instruction.branch, Guard.eval,
    Operation.branch, deterministicBranch, Configuration.zeroBranch, hl, hr,
    update_initial_last]
  rfl

@[simp] theorem flatIdentity_private (n : Nat) : (flatIdentity n).classicalPrivate = 0 := rfl
@[simp] theorem flatIdentity_quantum (n : Nat) : (flatIdentity n).quantumExtra = 0 := rfl
@[simp] theorem flatIdentity_length (n : Nat) : (flatIdentity n).code.length = 0 := rfl
@[simp] theorem flatAppendConstant_private (w : Nat) (bit : Bool) :
    (flatAppendConstant w bit).classicalPrivate = 1 := rfl
@[simp] theorem flatAppendConstant_quantum (w : Nat) (bit : Bool) :
    (flatAppendConstant w bit).quantumExtra = 0 := rfl
@[simp] theorem flatAppendConstant_length (w : Nat) (bit : Bool) :
    (flatAppendConstant w bit).code.length = 1 := rfl
@[simp] theorem flatAppendNand_private {w : Nat} (left right : Fin w) :
    (flatAppendNand left right).classicalPrivate = 1 := rfl
@[simp] theorem flatAppendNand_quantum {w : Nat} (left right : Fin w) :
    (flatAppendNand left right).quantumExtra = 0 := rfl
@[simp] theorem flatAppendNand_length {w : Nat} (left right : Fin w) :
    (flatAppendNand left right).code.length = 1 := rfl

/-- Output selection is a bounded wire table in the same finite primitive. -/
def Primitive.selectOutput {a b d : Nat} (p : Primitive a b) (output : Fin d → Fin b) :
    Primitive a d where
  classicalPrivate := p.classicalPrivate
  quantumExtra := p.quantumExtra
  code := p.code
  output i := p.output (output i)

theorem Primitive.selectOutput_law {a b d : Nat} (p : Primitive a b)
    (output : Fin d → Fin b) (x : Bits a) :
    (p.selectOutput output).law x = (p.law x).map (fun y i => y (output i)) := by
  apply eq_of_expect_eq
  intro test
  rw [Primitive.law_expect, expect_map, Primitive.law_expect]
  rfl

/-- Recursive syntax compilation produces one ordinary `Primitive`, whose
only executable content is a flat finite instruction list and wire indices. -/
def flatProgram {σ : Signature} (impl : Implementation σ) {n w : Nat}
    (program : EncodedOracleDAG.Program σ n w) : Primitive n w :=
  match program with
  | .inputs _ => flatIdentity _
  | .const prev bit => (flatProgram impl prev).flatSequence (flatAppendConstant _ bit)
  | .nand prev left right => (flatProgram impl prev).flatSequence (flatAppendNand left right)
  | .oracle prev op args enable =>
      (flatProgram impl prev).flatSequence (flatSite (impl op) args enable)

theorem flatProgram_law {σ : Signature} (impl : Implementation σ) {n w : Nat}
    (program : EncodedOracleDAG.Program σ n w) (x : Bits n) :
    (flatProgram impl program).law x = program.eval (semantics impl) x := by
  induction program with
  | inputs => exact flatIdentity_law _ _
  | const prev bit ih =>
      apply eq_of_expect_eq
      intro test
      simp only [flatProgram, Primitive.flatSequence_law, ih,
        EncodedOracleDAG.Program.eval, expect_bind, expect_map,
        flatAppendConstant_law, expect_pure]
  | nand prev left right ih =>
      apply eq_of_expect_eq
      intro test
      simp only [flatProgram, Primitive.flatSequence_law, ih,
        EncodedOracleDAG.Program.eval, expect_bind, expect_map,
        flatAppendNand_law, expect_pure]
  | oracle prev op args enable ih =>
      simp only [flatProgram, Primitive.flatSequence_law, ih,
        EncodedOracleDAG.Program.eval, semantics]
      congr 1
      funext y
      exact flatSite_law (impl op) args enable y

def flatCompile {σ : Signature} (impl : Implementation σ) {n m : Nat}
    (circuit : EncodedOracleDAG.Circuit σ n m) : Primitive n m :=
  (flatProgram impl circuit.program).selectOutput circuit.output

theorem flatCompile_law {σ : Signature} (impl : Implementation σ) {n m : Nat}
    (circuit : EncodedOracleDAG.Circuit σ n m) (x : Bits n) :
    (flatCompile impl circuit).law x = circuit.eval (semantics impl) x := by
  rw [flatCompile, Primitive.selectOutput_law, flatProgram_law]
  rfl

def flatSteps {σ : Signature} {n w : Nat} (program : EncodedOracleDAG.Program σ n w) : Nat :=
  program.constants + program.gates + program.calls

/-- Width-indexed structural bounds charge every complete classical copy,
every reserved quantum bank and every finite guarded-body instruction. -/
theorem flatProgram_dimensions_le {σ : Signature} (impl : Implementation σ) {n w : Nat}
    (program : EncodedOracleDAG.Program σ n w) (W : Nat) (width : w ≤ W) :
    (flatProgram impl program).classicalPrivate ≤
        flatSteps program * (W + 1) + program.oracleCost (fun op => (impl op).measuredResource) ∧
      (flatProgram impl program).quantumExtra ≤
        flatSteps program + program.oracleCost (fun op => (impl op).measuredResource) ∧
      (flatProgram impl program).code.length ≤
        flatSteps program * (2 * W + 1) +
          3 * program.oracleCost (fun op => (impl op).measuredResource) := by
  induction program with
  | inputs => simp [flatProgram, flatSteps, EncodedOracleDAG.Program.constants,
      EncodedOracleDAG.Program.gates, EncodedOracleDAG.Program.calls,
      EncodedOracleDAG.Program.oracleCost]
  | const prev bit ih =>
      rcases ih (by omega) with ⟨hc, hq, hl⟩
      simp only [flatProgram, Primitive.flatSequence_classicalPrivate,
        Primitive.flatSequence_quantumExtra, Primitive.flatSequence_code_length,
        flatAppendConstant_private, flatAppendConstant_quantum, flatAppendConstant_length,
        flatSteps, EncodedOracleDAG.Program.constants, EncodedOracleDAG.Program.gates,
        EncodedOracleDAG.Program.calls, EncodedOracleDAG.Program.oracleCost]
      dsimp only [flatSteps] at hc hq hl
      constructor
      · nlinarith
      constructor <;> nlinarith
  | nand prev left right ih =>
      rcases ih (by omega) with ⟨hc, hq, hl⟩
      simp only [flatProgram, Primitive.flatSequence_classicalPrivate,
        Primitive.flatSequence_quantumExtra, Primitive.flatSequence_code_length,
        flatAppendNand_private, flatAppendNand_quantum, flatAppendNand_length,
        flatSteps, EncodedOracleDAG.Program.constants, EncodedOracleDAG.Program.gates,
        EncodedOracleDAG.Program.calls, EncodedOracleDAG.Program.oracleCost]
      dsimp only [flatSteps] at hc hq hl
      constructor
      · nlinarith
      constructor <;> nlinarith
  | oracle prev op args enable ih =>
      rcases ih (by omega) with ⟨hc, hq, hl⟩
      have hprivate : σ.inputArity op + (impl op).classicalPrivate + σ.outputArity op ≤
          (impl op).measuredResource := by simp only [Primitive.measuredResource]; omega
      have hquantum : (impl op).quantumExtra ≤ (impl op).measuredResource :=
        (impl op).dimensions_le_measuredResource.2.2.2.1
      have hbody : 2 * σ.inputArity op + 3 * (impl op).code.length +
          2 * σ.outputArity op ≤ 3 * (impl op).measuredResource := by
        simp only [Primitive.measuredResource, Primitive.circuitClock]
        omega
      have hsite := flatSite_code_length_le (impl op) args enable
      simp only [flatProgram, Primitive.flatSequence_classicalPrivate,
        Primitive.flatSequence_quantumExtra, Primitive.flatSequence_code_length,
        flatSite_classicalPrivate, flatSite_quantumExtra,
        flatSteps, EncodedOracleDAG.Program.constants, EncodedOracleDAG.Program.gates,
        EncodedOracleDAG.Program.calls, EncodedOracleDAG.Program.oracleCost]
      dsimp only [flatSteps] at hc hq hl
      constructor
      · nlinarith
      constructor <;> nlinarith

/-- A single fixed polynomial bounds actual code, workspace and serialized
wire operands of the compiled primitive family. -/
theorem flatCompiled_polynomialFamily {sig : Nat → Signature} {inputs outputs : Nat → Nat}
    (impl : ∀ N, Implementation (sig N))
    (circuit : ∀ N, EncodedOracleDAG.Circuit (sig N) (inputs N) (outputs N))
    (hi : PolynomiallyBounded inputs) (ho : PolynomiallyBounded outputs)
    (hconst : PolynomiallyBounded (fun N => (circuit N).program.constants))
    (hnand : PolynomiallyBounded (fun N => (circuit N).program.gates))
    (hcalls : PolynomiallyBounded (fun N => (circuit N).program.calls))
    (hprimitive : PolynomiallyBounded (fun N =>
      (circuit N).program.oracleCost (fun op => (impl N op).measuredResource))) :
    PolynomialFamily (fun N => flatCompile (impl N) (circuit N)) := by
  have hw : PolynomiallyBounded (fun N => (circuit N).wires) :=
    polynomiallyBounded_of_le
      (polynomiallyBounded_add
        (polynomiallyBounded_add (polynomiallyBounded_add hi hconst) hnand) hprimitive)
      (fun N => source_wires_le (impl N) (circuit N).program)
  have hs : PolynomiallyBounded (fun N => flatSteps (circuit N).program) :=
    polynomiallyBounded_add (polynomiallyBounded_add hconst hnand) hcalls
  have hprivateBound := polynomiallyBounded_add
    (polynomiallyBounded_mul hs
      (polynomiallyBounded_add hw (polynomiallyBounded_const 1))) hprimitive
  have hquantumBound := polynomiallyBounded_add hs hprimitive
  have hlengthBound := polynomiallyBounded_add
    (polynomiallyBounded_mul hs (polynomiallyBounded_add
      (polynomiallyBounded_mul (polynomiallyBounded_const 2) hw) (polynomiallyBounded_const 1)))
    (polynomiallyBounded_mul (polynomiallyBounded_const 3) hprimitive)
  apply polynomialFamily_of_dimensions _ hi ho
  · exact polynomiallyBounded_of_le hprivateBound (fun N =>
      (flatProgram_dimensions_le (impl N) (circuit N).program (circuit N).wires (Nat.le_refl _)).1)
  · exact polynomiallyBounded_of_le hquantumBound (fun N =>
      (flatProgram_dimensions_le (impl N) (circuit N).program (circuit N).wires (Nat.le_refl _)).2.1)
  · exact polynomiallyBounded_of_le hlengthBound (fun N =>
      (flatProgram_dimensions_le (impl N) (circuit N).program (circuit N).wires (Nat.le_refl _)).2.2)

/-- Whole wrappers belong to the actual flat finite-gate law class, with no
extra hypothesis asserting membership or correctness of the wrapper. -/
theorem flatCompiled_law_admissible {sig : Nat → Signature} {inputs outputs : Nat → Nat}
    (impl : ∀ N, Implementation (sig N))
    (circuit : ∀ N, EncodedOracleDAG.Circuit (sig N) (inputs N) (outputs N))
    (hi : PolynomiallyBounded inputs) (ho : PolynomiallyBounded outputs)
    (hconst : PolynomiallyBounded (fun N => (circuit N).program.constants))
    (hnand : PolynomiallyBounded (fun N => (circuit N).program.gates))
    (hcalls : PolynomiallyBounded (fun N => (circuit N).program.calls))
    (hprimitive : PolynomiallyBounded (fun N =>
      (circuit N).program.oracleCost (fun op => (impl N op).measuredResource))) :
    NonuniformPolynomialLaw (fun N => (circuit N).eval (semantics (impl N))) := by
  exact ⟨fun N => flatCompile (impl N) (circuit N),
    flatCompiled_polynomialFamily impl circuit hi ho hconst hnand hcalls hprimitive,
    fun N x => flatCompile_law (impl N) (circuit N) x⟩

end NuSeal.QuantumOracleBackend

#print axioms NuSeal.QuantumOracleBackend.flatProgram_law
#print axioms NuSeal.QuantumOracleBackend.flatCompile_law
#print axioms NuSeal.QuantumOracleBackend.flatProgram_dimensions_le
#print axioms NuSeal.QuantumOracleBackend.flatCompiled_polynomialFamily
#print axioms NuSeal.QuantumOracleBackend.flatCompiled_law_admissible
