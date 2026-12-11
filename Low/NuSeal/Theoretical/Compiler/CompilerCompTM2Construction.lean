import Theoretical.Compiler.CompilerCompCircuitConstruct
import Theoretical.Compiler.CompilerTagCircuitResources
import Theoretical.Probability.FiniteVariation

/-!
# Ordinary-input TM2 for initial compiler construction and row mixing

Every raw input is consumed as an ordinary Boolean vector. The finite control
contains the fixed NAND program, never a coefficient-computation callback.
The gate, serialization, complete-control and transition bounds are explicit
polynomials in public input size, cell count, widths and number of row stages.
-/
noncomputable section
namespace NuSeal.CompilerCompCircuit
open NandArithmetic Turing Computability FiniteRealLaw

/-- Literal source cost includes unary gate and output addresses. -/
def constructionLiteralBound (m k w rawWidth stages : Nat) : Nat :=
  let g := constructionGateBound k w rawWidth stages
  m + g*(2*(m+g)+3) + (k*(w+1))*(m+g+2) + 3

theorem constructionCircuit_literal_le {m k rawWidth : Nat} (seed : Fin m) (w q : Nat)
    (cells : Fin k → InitialCell (m+2) rawWidth) (us : List (Batch (m+2) k w)) :
    NandTM2Framing.literalSize (constructionCircuit seed w q cells us) ≤
      constructionLiteralBound m k w rawWidth us.length := by
  exact CompilerTagCircuit.literalSize_le_of_gates_le _ _
    (constructionCircuit_gates_le seed w q cells us)

theorem constructionCircuit_control_le {m k rawWidth : Nat} (seed : Fin m) (w q : Nat)
    (cells : Fin k → InitialCell (m+2) rawWidth) (us : List (Batch (m+2) k w)) :
    (NandTM2Framing.controlDescription (NandTM2Framing.header m)
      (NandTM2Framing.suffix (constructionCircuit seed w q cells us))).length ≤
        433*(constructionLiteralBound m k w rawWidth us.length + 30)^2 := by
  exact (NandTM2Framing.circuit_controlDescription_length_le _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right
      (constructionCircuit_literal_le seed w q cells us) 30) 2))

def constructionTimeBound (m k w rawWidth stages : Nat) : Nat :=
  24*(m + constructionLiteralBound m k w rawWidth stages)^2

theorem constructionCircuit_clock_le {m k rawWidth : Nat} (seed : Fin m) (w q : Nat)
    (cells : Fin k → InitialCell (m+2) rawWidth) (us : List (Batch (m+2) k w)) :
    NandTM2Framing.totalClock (constructionCircuit seed w q cells us) ≤
      constructionTimeBound m k w rawWidth us.length := by
  have h := NandTM2Framing.totalClock_le (constructionCircuit seed w q cells us) (fun _ => false)
  simp only [List.length_ofFn] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_left (constructionCircuit_literal_le seed w q cells us) m) 2))

/-- Correct ordinary-input execution includes initialization, all row updates,
and all emitted coefficient bits; no precomputed matrix is on the input tape. -/
def constructionOutputsInTime {m k rawWidth : Nat} (seed : Fin m) (w q : Nat)
    (cells : Fin k → InitialCell (m+2) rawWidth) (us : List (Batch (m+2) k w))
    (hq : 0 < q) (hfit : q ≤ 2^w) (x : Fin m → Bool) :
    TM2OutputsInTime (NandTM2Framing.circuitMachine (constructionCircuit seed w q cells us))
      (List.ofFn x) (some (List.ofFn (constructionBits w q cells us x)))
        (constructionTimeBound m k w rawWidth us.length) where
  steps := NandTM2Framing.totalClock (constructionCircuit seed w q cells us)
  evals_in_steps := by
    simpa only [NandTM2Framing.outputsInExactTime, constructionCircuit_eval seed w q cells us x hq hfit] using
      (NandTM2Framing.outputsInExactTime (constructionCircuit seed w q cells us) x).evals_in_steps
  steps_le_m := constructionCircuit_clock_le seed w q cells us

/-- Read the actual output stack after the certified transition clock. -/
def constructionRunOutput {m k rawWidth : Nat} (seed : Fin m) (w q : Nat)
    (cells : Fin k → InitialCell (m+2) rawWidth) (us : List (Batch (m+2) k w))
    (x : Fin m → Bool) : Option (List Bool) :=
  (NandTM2Framing.run (NandTM2Framing.header m)
    (NandTM2Framing.suffix (constructionCircuit seed w q cells us))
    (NandTM2Framing.totalClock (constructionCircuit seed w q cells us))
    (initList (NandTM2Framing.circuitMachine (constructionCircuit seed w q cells us))
      (List.ofFn x))).map (fun st => st.stk .output)

theorem constructionRunOutput_eq {m k rawWidth : Nat} (seed : Fin m) (w q : Nat)
    (cells : Fin k → InitialCell (m+2) rawWidth) (us : List (Batch (m+2) k w))
    (hq : 0 < q) (hfit : q ≤ 2^w) (x : Fin m → Bool) :
    constructionRunOutput seed w q cells us x = some (List.ofFn (constructionBits w q cells us x)) := by
  unfold constructionRunOutput
  rw [NandTM2Framing.circuit_run, constructionCircuit_eval seed w q cells us x hq hfit]
  rfl

def constructionMachineOutput {m k rawWidth : Nat} (seed : Fin m) (w q : Nat)
    (cells : Fin k → InitialCell (m+2) rawWidth) (us : List (Batch (m+2) k w))
    (x : Fin m → Bool) : Fin (k*(w+1)) → Bool :=
  ((constructionRunOutput seed w q cells us x).bind (NandTM2.vectorDecode (k*(w+1)))).getD
    (fun _ => false)

theorem constructionMachineOutput_eq {m k rawWidth : Nat} (seed : Fin m) (w q : Nat)
    (cells : Fin k → InitialCell (m+2) rawWidth) (us : List (Batch (m+2) k w))
    (hq : 0 < q) (hfit : q ≤ 2^w) (x : Fin m → Bool) :
    constructionMachineOutput seed w q cells us x = constructionBits w q cells us x := by
  unfold constructionMachineOutput
  rw [constructionRunOutput_eq seed w q cells us hq hfit x]
  change (NandTM2.vectorDecode _ (List.ofFn (constructionBits w q cells us x))).getD _ = _
  rw [NandTM2.vectorDecode_ofFn]
  rfl

/-- The machine's actual outputs have the transparent arithmetic law for every
input distribution, including correlated descriptor and compiler tape bits. -/
theorem constructionMachineOutput_law {m k rawWidth : Nat} (seed : Fin m) (w q : Nat)
    (cells : Fin k → InitialCell (m+2) rawWidth) (us : List (Batch (m+2) k w))
    (hq : 0 < q) (hfit : q ≤ 2^w) (μ : FiniteRealLaw (Fin m → Bool)) :
    μ.map (constructionMachineOutput seed w q cells us) = μ.map (constructionBits w q cells us) := by
  congr 1
  funext x
  exact constructionMachineOutput_eq seed w q cells us hq hfit x

end NuSeal.CompilerCompCircuit
