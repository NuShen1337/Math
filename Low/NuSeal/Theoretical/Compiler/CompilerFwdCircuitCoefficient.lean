import Theoretical.Compiler.CompilerFwdCircuitCore
import Theoretical.Compiler.CompilerCompCircuitOriginalLayout

set_option backward.isDefEq.respectTransparency false

/-! # Actual unmixed Fwd coefficients, canonically encoded by NAND syntax -/
noncomputable section
namespace NuSeal.CompilerFwdCircuit
open Compiler CompilerCompCircuit CompilerMatrix NandArithmetic SourceEncoding

/-- Fixed integer data selects the two synthesized constant wires. -/
def constantEncoding {n : Nat} (zero one : Fin n) (w : Nat) (z : Int) : Circuit n (w+1) :=
  Circuit.select (fun b => if bitToBool (encodeCoefficient w z b) then one else zero)

@[simp] theorem constantEncoding_eval {n : Nat} (zero one : Fin n) (w : Nat) (z : Int)
    (x : Fin n → Bool) (hz : x zero = false) (ho : x one = true) :
    (constantEncoding zero one w z).eval x = fun b => bitToBool (encodeCoefficient w z b) := by
  funext b
  simp only [constantEncoding, Circuit.eval_select, Function.comp_apply]
  split <;> simp_all

@[simp] theorem constantEncoding_gates {n : Nat} (zero one : Fin n) (w : Nat) (z : Int) :
    (constantEncoding zero one w z).gates = 0 := rfl

/-- The original Boolean positive or complement track, with canonical zero. -/
def bitEncoding {n : Nat} (zero one : Fin n) (w : Nat) (bit : Circuit n 1) : Circuit n (w+1) :=
  Circuit.muxWords bit (constantEncoding zero one w 1) (constantEncoding zero one w 0)

@[simp] theorem bitEncoding_eval {n : Nat} (zero one : Fin n) (w : Nat) (bit : Circuit n 1)
    (x : Fin n → Bool) (hz : x zero = false) (ho : x one = true) :
    (bitEncoding zero one w bit).eval x =
      fun b => bitToBool (encodeCoefficient w (bitInt (bit.eval x 0)) b) := by
  rw [bitEncoding, Circuit.eval_muxWords, constantEncoding_eval _ _ _ _ _ hz ho,
    constantEncoding_eval _ _ _ _ _ hz ho]
  cases bit.eval x 0 <;> rfl

@[simp] theorem bitEncoding_gates {n : Nat} (zero one : Fin n) (w : Nat) (bit : Circuit n 1) :
    (bitEncoding zero one w bit).gates = bit.gates+8*(w+1) := by simp [bitEncoding]

/-- Literal Fwd answer blocks: positive, negative, base-four pins, identity/filler.
Every nonconstant polynomial coefficient is zero. -/
def forwardCoefficientCircuit {n v c : Nat} {P F : Type*}
    (zero one : Fin n) (w : Nat) (wires : Fin v → Fin n)
    (specs : Fin c → ClauseSpec (Fin v) n) (pin : P → Int)
    (column : FullColumn (ExtendedVar (Fin v) (Fin c)) P F) (degree : Fin 256) : Circuit n (w+1) :=
  if degree = 0 then
    match column with
    | .inl (.inl i) => bitEncoding zero one w (extendedCircuit wires specs i)
    | .inl (.inr (.inl i)) => bitEncoding zero one w ((extendedCircuit wires specs i).comp Circuit.not)
    | .inl (.inr (.inr p)) => constantEncoding zero one w (pin p)
    | .inr _ => constantEncoding zero one w 0
  else constantEncoding zero one w 0

/-- Exact all-input coefficient equality; a false output clause is not replaced
by an accepting-case shortcut. -/
theorem forwardCoefficientCircuit_eval {n v c : Nat} {P F : Type*}
    (zero one : Fin n) (w : Nat) (wires : Fin v → Fin n)
    (specs : Fin c → ClauseSpec (Fin v) n) (pin : P → Int)
    (column : FullColumn (ExtendedVar (Fin v) (Fin c)) P F) (degree : Fin 256)
    (x : Fin n → Bool) (hz : x zero = false) (ho : x one = true) :
    (forwardCoefficientCircuit zero one w wires specs pin column degree).eval x =
      fun b => bitToBool (encodeCoefficient w
        (answerVector (forward (fun c => (specs c).eval x) pin (0 : Fin 256) (x ∘ wires))
          column degree) b) := by
  by_cases hd : degree = 0
  · subst degree
    rcases column with (i | i | p) | f <;>
      simp [forwardCoefficientCircuit, answerVector, forward, constantCoeff,
        constantEncoding_eval _ _ _ _ _ hz ho, bitEncoding_eval _ _ _ _ _ hz ho,
        extendedCircuit_eval]
  · rcases column with (i | i | p) | f <;>
      simp [forwardCoefficientCircuit, hd, answerVector, forward, constantCoeff,
        constantEncoding_eval _ _ _ _ _ hz ho]

theorem forwardCoefficientCircuit_gates_le {n v c : Nat} {P F : Type*}
    (zero one : Fin n) (w : Nat) (wires : Fin v → Fin n)
    (specs : Fin c → ClauseSpec (Fin v) n) (pin : P → Int)
    (column : FullColumn (ExtendedVar (Fin v) (Fin c)) P F) (degree : Fin 256) :
    (forwardCoefficientCircuit zero one w wires specs pin column degree).gates ≤ 38+8*(w+1) := by
  by_cases hd : degree = 0
  · rcases column with (i | i | p) | f <;> simp only [forwardCoefficientCircuit, hd, ↓reduceIte]
    · rw [bitEncoding_gates]; have h := extendedCircuit_gates_le wires specs i; omega
    · rw [bitEncoding_gates, Circuit.gates_comp, Circuit.gates_not]
      have h := extendedCircuit_gates_le wires specs i; omega
    · simp
    · simp
  · simp [forwardCoefficientCircuit, hd]

/-- A numeric-parameter presentation of the original unmixed Fwd, solely to
transport its descriptor-independent layouts. This is the original `forward`. -/
def parameterForward (p : Parameters) (clauses : Fin p.c → Clause (Fin p.v))
    (assignment : Fin p.v → Bool) : Fin p.width → Fin 256 → Int :=
  fun j k => answerVector (forward clauses (pinProfile p.remainder) (0 : Fin 256) assignment)
    ((parameterColumnLayout p).symm j) k

/-- A bound for every original coefficient is valid even at nonaccepting points. -/
theorem parameterForward_abs_le (p : Parameters) (clauses : Fin p.c → Clause (Fin p.v))
    (assignment : Fin p.v → Bool) (j : Fin p.width) (k : Fin 256) :
    |parameterForward p clauses assignment j k| ≤ (p.radius : Int) := by
  have hB : 1 ≤ p.radius := by
    have h := parameter_boolean_lt_radius_sq p
    by_contra hn
    have he : p.radius = 0 := by omega
    simp [he] at h
  unfold parameterForward
  generalize (parameterColumnLayout p).symm j = column
  rcases column with (i | i | pin) | filler
  · simp only [answerVector, Sum.elim_inl, forward, constantCoeff]
    split_ifs <;> first | (cases extendedAssignment clauses assignment i <;> simp [bitInt]; exact_mod_cast hB) | positivity
  · simp only [answerVector, Sum.elim_inl, Sum.elim_inr, forward, constantCoeff]
    split_ifs <;> first | (cases extendedAssignment clauses assignment i <;> simp [bitInt]; exact_mod_cast hB) | positivity
  · simp only [answerVector, Sum.elim_inl, Sum.elim_inr, forward, constantCoeff]
    split_ifs
    · exact pinProfile_abs_le p.radius p.t pin
    · simp
  · simp [answerVector, forward]

end NuSeal.CompilerFwdCircuit
