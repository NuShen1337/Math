import Theoretical.Transfer.Quantum.QuantumOracleBackendResources

/-!
# Full controller resource closure for supplied legal quantum programs

The hypotheses concern actual source syntax and actual primitive code sizes.
They do not assume admission, efficiency or the desired law of a whole wrapper.
Both site code and classical wire/control literals are serialized and charged.
All family bounds use one fixed polynomial chosen before the numeric index N.
-/
namespace NuSeal.QuantumOracleBackend
open EncodedOracleDAG WrapperResources

theorem Primitive.input_le_resource {a b : Nat} (p : Primitive a b) :
    a ≤ p.measuredResource := by simp only [measuredResource]; omega

theorem Primitive.output_le_resource {a b : Nat} (p : Primitive a b) :
    b ≤ p.measuredResource := by simp only [measuredResource]; omega

theorem Primitive.dataBits_le_resource {a b : Nat} (p : Primitive a b) :
    dataBits p.data ≤ p.measuredResource := by
  simp only [measuredResource, literal, length_encodeData]; omega

theorem Primitive.clock_le_resource {a b : Nat} (p : Primitive a b) :
    p.circuitClock ≤ p.measuredResource := by simp only [measuredResource]; omega

theorem Primitive.quantum_le_resource {a b : Nat} (p : Primitive a b) :
    p.quantumExtra + 1 ≤ p.measuredResource := by simp only [measuredResource]; omega

theorem Primitive.classical_le_resource {a b : Nat} (p : Primitive a b) :
    a + p.classicalPrivate ≤ p.measuredResource := by simp only [measuredResource]; omega

namespace Controller

def data {n w : Nat} (p : Controller n w) : List Nat :=
  match p with
  | .inputs _ => [0, n]
  | .const prev b => prev.data ++ [1, if b then 1 else 0]
  | .nand prev l r => prev.data ++ [2, l.val, r.val]
  | .fresh prev body args enable =>
      prev.data ++ [3, enable.val] ++ body.data ++ List.ofFn (fun i => (args i).val)

/-- Includes all private classical copies loaded at enabled sites. -/
def privateClassicalWires {n w : Nat} (p : Controller n w) : Nat :=
  match p with
  | .inputs _ => 0
  | .const prev _ => prev.privateClassicalWires
  | .nand prev _ _ => prev.privateClassicalWires
  | @fresh _ _ a _ prev body _ _ =>
      prev.privateClassicalWires + (a + body.classicalPrivate)

/-- Every site charges its guard and its complete finite instrument clock.
The disabled branch only writes zeros and is bounded by the same clock. -/
def circuitClock {n w : Nat} (p : Controller n w) : Nat :=
  match p with
  | .inputs _ => n
  | .const prev _ => prev.circuitClock + 1
  | .nand prev _ _ => prev.circuitClock + 1
  | .fresh prev body _ _ => prev.circuitClock + 1 + body.circuitClock

end Controller

variable {σ : Signature}

theorem oracleCost_mono (p : EncodedOracleDAG.Program σ n w) (f g : σ.Op → Nat)
    (h : ∀ op, f op ≤ g op) : p.oracleCost f ≤ p.oracleCost g := by
  induction p <;> simp_all [EncodedOracleDAG.Program.oracleCost]
  exact Nat.add_le_add ‹_› (h _)

theorem lower_dataBits_le (impl : Implementation σ) {n w : Nat}
    (p : EncodedOracleDAG.Program σ n w) (W : Nat) (hw : w ≤ W) :
    dataBits (lower impl p).data ≤ n + 2 + 4 * p.constants +
      (2 * W + 3) * p.gates +
      (W + 1) * p.oracleCost (fun op => (impl op).measuredResource) +
      (W + 4) * p.calls := by
  induction p with
  | inputs => simp [lower, Controller.data, dataBits, EncodedOracleDAG.Program.constants,
      EncodedOracleDAG.Program.gates, EncodedOracleDAG.Program.oracleCost,
      EncodedOracleDAG.Program.calls]; omega
  | const prev bit ih =>
      have hp := ih (by omega)
      cases bit <;>
        simp only [lower, Controller.data, dataBits_append, dataBits_cons, dataBits_nil,
          EncodedOracleDAG.Program.constants, EncodedOracleDAG.Program.gates,
          EncodedOracleDAG.Program.oracleCost, EncodedOracleDAG.Program.calls,
          Bool.false_eq_true, ↓reduceIte] <;> omega
  | nand prev l r ih =>
      have hp := ih (by omega)
      simp only [lower, Controller.data, dataBits_append, dataBits_cons, dataBits_nil,
        EncodedOracleDAG.Program.constants, EncodedOracleDAG.Program.gates,
        EncodedOracleDAG.Program.oracleCost, EncodedOracleDAG.Program.calls]
      nlinarith [l.isLt, r.isLt]
  | oracle prev op args enable ih =>
      have hp := ih (by omega)
      have hd := (impl op).dataBits_le_resource
      have ha := (impl op).input_le_resource
      have hi := dataBits_ofFn_le args
      have him := Nat.mul_le_mul_right W ha
      have hpw := Nat.le_trans (Nat.le_add_right _ (σ.outputArity op)) hw
      have hiw := Nat.mul_le_mul_left (σ.inputArity op) hpw
      simp only [lower, Controller.data, dataBits_append, dataBits_cons, dataBits_nil,
        EncodedOracleDAG.Program.constants, EncodedOracleDAG.Program.gates,
        EncodedOracleDAG.Program.oracleCost, EncodedOracleDAG.Program.calls]
      nlinarith [enable.isLt]

theorem lower_clock_le (impl : Implementation σ) {n w : Nat}
    (p : EncodedOracleDAG.Program σ n w) :
    (lower impl p).circuitClock ≤ n + p.constants + p.gates + p.calls +
      p.oracleCost (fun op => (impl op).measuredResource) := by
  induction p with
  | inputs => simp [lower, Controller.circuitClock, EncodedOracleDAG.Program.constants,
      EncodedOracleDAG.Program.gates, EncodedOracleDAG.Program.calls,
      EncodedOracleDAG.Program.oracleCost]
  | const prev bit ih =>
      simp only [lower, Controller.circuitClock, EncodedOracleDAG.Program.constants,
        EncodedOracleDAG.Program.gates, EncodedOracleDAG.Program.calls,
        EncodedOracleDAG.Program.oracleCost]; omega
  | nand prev l r ih =>
      simp only [lower, Controller.circuitClock, EncodedOracleDAG.Program.constants,
        EncodedOracleDAG.Program.gates, EncodedOracleDAG.Program.calls,
        EncodedOracleDAG.Program.oracleCost]; omega
  | oracle prev op args enable ih =>
      have hc := (impl op).clock_le_resource
      simp only [lower, Controller.circuitClock, EncodedOracleDAG.Program.constants,
        EncodedOracleDAG.Program.gates, EncodedOracleDAG.Program.calls,
        EncodedOracleDAG.Program.oracleCost]; omega

theorem lower_quantumWires_le (impl : Implementation σ) {n w : Nat}
    (p : EncodedOracleDAG.Program σ n w) :
    (lower impl p).quantumWires ≤ p.oracleCost (fun op => (impl op).measuredResource) := by
  rw [lower_quantumWires]
  exact oracleCost_mono p _ _ (fun op => (impl op).quantum_le_resource)

theorem lower_privateClassicalWires_le (impl : Implementation σ) {n w : Nat}
    (p : EncodedOracleDAG.Program σ n w) :
    (lower impl p).privateClassicalWires ≤
      p.oracleCost (fun op => (impl op).measuredResource) := by
  induction p with
  | inputs => rfl
  | const prev bit ih => exact ih
  | nand prev l r ih => exact ih
  | oracle prev op args enable ih =>
      exact Nat.add_le_add ih (impl op).classical_le_resource

theorem source_wires_le (impl : Implementation σ) {n w : Nat}
    (p : EncodedOracleDAG.Program σ n w) :
    w ≤ n + p.constants + p.gates +
      p.oracleCost (fun op => (impl op).measuredResource) := by
  have ho : p.oracleWires ≤ p.oracleCost (fun op => (impl op).measuredResource) := by
    induction p with
    | inputs => rfl
    | const prev bit ih => exact ih
    | nand prev l r ih => exact ih
    | oracle prev op args enable ih => exact Nat.add_le_add ih (impl op).output_le_resource
  have hw := p.wire_count
  omega

def Circuit.literal {n m : Nat} (c : Circuit n m) : List Bool :=
  encodeData (c.program.data ++ List.ofFn (fun i => (c.output i).val))

def Circuit.measuredResource {n m : Nat} (c : Circuit n m) : Nat :=
  n + m + c.wires + c.program.quantumWires + c.program.privateClassicalWires +
    c.program.circuitClock + c.literal.length

def PolynomialControllerFamily {inputs outputs : Nat → Nat}
    (f : ∀ N, Circuit (inputs N) (outputs N)) : Prop :=
  PolynomiallyBounded (fun N => (f N).measuredResource)

theorem compiled_polynomialFamily {sig : Nat → Signature} {inputs outputs : Nat → Nat}
    (impl : ∀ N, Implementation (sig N))
    (c : ∀ N, EncodedOracleDAG.Circuit (sig N) (inputs N) (outputs N))
    (hi : PolynomiallyBounded inputs) (ho : PolynomiallyBounded outputs)
    (hconst : PolynomiallyBounded (fun N => (c N).program.constants))
    (hnand : PolynomiallyBounded (fun N => (c N).program.gates))
    (hcalls : PolynomiallyBounded (fun N => (c N).program.calls))
    (hprimitive : PolynomiallyBounded (fun N =>
      (c N).program.oracleCost (fun op => (impl N op).measuredResource))) :
    PolynomialControllerFamily (fun N => compile (impl N) (c N)) := by
  have hw : PolynomiallyBounded (fun N => (c N).wires) :=
    polynomiallyBounded_of_le
      (polynomiallyBounded_add
        (polynomiallyBounded_add (polynomiallyBounded_add hi hconst) hnand) hprimitive)
      (fun N => source_wires_le (impl N) (c N).program)
  have hq := polynomiallyBounded_of_le hprimitive
    (fun N => lower_quantumWires_le (impl N) (c N).program)
  have hp := polynomiallyBounded_of_le hprimitive
    (fun N => lower_privateClassicalWires_le (impl N) (c N).program)
  have hclock := polynomiallyBounded_of_le
    (polynomiallyBounded_add
      (polynomiallyBounded_add
        (polynomiallyBounded_add (polynomiallyBounded_add hi hconst) hnand) hcalls) hprimitive)
    (fun N => lower_clock_le (impl N) (c N).program)
  have hdata := polynomiallyBounded_of_le
    (polynomiallyBounded_add
      (polynomiallyBounded_add
        (polynomiallyBounded_add
          (polynomiallyBounded_add hi (polynomiallyBounded_const 2))
          (polynomiallyBounded_mul (polynomiallyBounded_const 4) hconst))
        (polynomiallyBounded_mul
          (polynomiallyBounded_add
            (polynomiallyBounded_mul (polynomiallyBounded_const 2) hw)
            (polynomiallyBounded_const 3)) hnand))
      (polynomiallyBounded_mul
        (polynomiallyBounded_add hw (polynomiallyBounded_const 1)) hprimitive)
      |> fun h => polynomiallyBounded_add h
        (polynomiallyBounded_mul
          (polynomiallyBounded_add hw (polynomiallyBounded_const 4)) hcalls))
    (fun N => lower_dataBits_le (impl N) (c N).program (c N).wires (Nat.le_refl _))
  have hout := polynomiallyBounded_of_le (polynomiallyBounded_mul ho hw)
    (fun N => dataBits_ofFn_le (c N).output)
  have hlit : PolynomiallyBounded (fun N => (compile (impl N) (c N)).literal.length) := by
    simpa only [Circuit.literal, length_encodeData, dataBits_append, compile] using
      polynomiallyBounded_add hdata hout
  exact polynomiallyBounded_add
    (polynomiallyBounded_add
      (polynomiallyBounded_add
        (polynomiallyBounded_add (polynomiallyBounded_add hi ho) hw) hq) hp) hclock
    |> fun h => polynomiallyBounded_add h hlit

/-- The instrument circuit itself is the witness, together with its derived law. -/
def NonuniformPolynomialInstrumentLaw {inputs outputs : Nat → Nat}
    (law : ∀ N, Bits (inputs N) → FiniteRealLaw (Bits (outputs N))) : Prop :=
  ∃ f : ∀ N, Circuit (inputs N) (outputs N), PolynomialControllerFamily f ∧
    ∀ N x, ((f N).execute x).outputLaw = law N x

theorem compiled_law_admissible {sig : Nat → Signature} {inputs outputs : Nat → Nat}
    (impl : ∀ N, Implementation (sig N))
    (c : ∀ N, EncodedOracleDAG.Circuit (sig N) (inputs N) (outputs N))
    (hi : PolynomiallyBounded inputs) (ho : PolynomiallyBounded outputs)
    (hconst : PolynomiallyBounded (fun N => (c N).program.constants))
    (hnand : PolynomiallyBounded (fun N => (c N).program.gates))
    (hcalls : PolynomiallyBounded (fun N => (c N).program.calls))
    (hprimitive : PolynomiallyBounded (fun N =>
      (c N).program.oracleCost (fun op => (impl N op).measuredResource))) :
    NonuniformPolynomialInstrumentLaw (fun N => (c N).eval (semantics (impl N))) := by
  exact ⟨fun N => compile (impl N) (c N),
    compiled_polynomialFamily impl c hi ho hconst hnand hcalls hprimitive,
    fun N x => compile_outputLaw (impl N) (c N) x⟩

end NuSeal.QuantumOracleBackend
