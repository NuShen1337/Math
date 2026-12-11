import Theoretical.Primitives.KEPrivacy
import Theoretical.Source.SourceCircuitChecks

/-! # The actual two-output NAND graph for the total KE function

Inputs are witness, padded statement, message, and full probe. Constants are
synthesized by three NAND gates from the message wire, never supplied as free
inputs. The verifier DAG is included exactly once. No semantic proof is stored
in circuit syntax. Every input, including nonzero probes with message `true`,
is covered by the refinement theorem.
-/
set_option maxHeartbeats 4000000
namespace NuSeal.KESelectorCircuit
open NandArithmetic
open scoped BigOperators

abbrev Bits (n : Nat) := Fin n → Bool
abbrev inputs (κ Lw : Nat) := Lw + KE.knownCount κ Lw

def witnessSlot {κ Lw : Nat} (i : Fin Lw) : Fin (inputs κ Lw) :=
  i.castAdd (KE.knownCount κ Lw)
def statementSlot {κ Lw : Nat} (i : Fin κ) : Fin (inputs κ Lw) :=
  (i.castAdd (Lw + 1)).natAdd Lw
def messageSlot (κ Lw : Nat) : Fin (inputs κ Lw) :=
  ((0 : Fin (Lw + 1)).natAdd κ).natAdd Lw
def probeSlot {κ Lw : Nat} (i : Fin Lw) : Fin (inputs κ Lw) :=
  (i.succ.natAdd κ).natAdd Lw

def witness {κ Lw : Nat} (x : Bits (inputs κ Lw)) : Bits Lw := x ∘ witnessSlot
def statement {κ Lw : Nat} (x : Bits (inputs κ Lw)) : Bits κ := x ∘ statementSlot
def probe {κ Lw : Nat} (x : Bits (inputs κ Lw)) : Bits Lw := x ∘ probeSlot

/-- One is NAND(seed, NAND(seed,seed)); the inverter then supplies zero. -/
def constants {n : Nat} (seed : Fin n) : Circuit n 2 :=
  (((Circuit.select (fun _ : Fin 1 => seed)).fanout
    (Circuit.not.relabel (fun _ => seed))).comp Circuit.nand).comp
      (Circuit.not.fanout (Circuit.select id))

@[simp] theorem constants_eval {n : Nat} (seed : Fin n) (x : Bits n) :
    (constants seed).eval x = fun i : Fin 2 => i.val == 1 := by
  funext i
  fin_cases i <;> simp [constants, Fin.append, Fin.addCases, Function.comp_def]

@[simp] theorem constants_gates {n : Nat} (seed : Fin n) :
    (constants seed).gates = 3 := by simp [constants]

def pinned {n : Nat} (x : Bits n) : Bits (n + 2) :=
  Fin.append x (fun i : Fin 2 => i.val == 1)
def zero (n : Nat) : Fin (n + 2) := (0 : Fin 2).natAdd n
def one (n : Nat) : Fin (n + 2) := (1 : Fin 2).natAdd n
@[simp] theorem pinned_left {n : Nat} (x : Bits n) (i : Fin n) :
    pinned x (i.castAdd 2) = x i := by simp [pinned]
@[simp] theorem pinned_zero {n : Nat} (x : Bits n) : pinned x (zero n) = false := by
  simp [pinned, zero]
@[simp] theorem pinned_one {n : Nat} (x : Bits n) : pinned x (one n) = true := by
  simp [pinned, one]

def parityFold : {n : Nat} → Bits n → Bits n → Bool
  | 0, _, _ => false
  | n + 1, a, b => parityFold (fun i => a i.castSucc) (fun i => b i.castSucc) ^^
      (a (Fin.last n) && b (Fin.last n))

theorem fieldBit_xor (a b : Bool) :
    KE.fieldBit (a ^^ b) = KE.fieldBit a + KE.fieldBit b := by
  cases a <;> cases b <;> decide
theorem fieldBit_and (a b : Bool) :
    KE.fieldBit (a && b) = KE.fieldBit a * KE.fieldBit b := by
  cases a <;> cases b <;> simp [KE.fieldBit]

theorem parityFold_field {n : Nat} (a b : Bits n) :
    KE.fieldBit (parityFold a b) = ∑ i, KE.fieldBit (a i) * KE.fieldBit (b i) := by
  induction n with
  | zero => simp [parityFold, KE.fieldBit]
  | succ n ih => rw [parityFold, fieldBit_xor, fieldBit_and, ih, Fin.sum_univ_castSucc]

theorem parityFold_eq_parity {n : Nat} (a b : Bits n) : parityFold a b = KE.parity a b := by
  unfold KE.parity
  rw [← parityFold_field]
  cases parityFold a b <;> simp [KE.fieldBit]

/-- A six-gate step adds one witness/probe product to the shared XOR fold. -/
def parityCircuit {n : Nat} (z : Fin n) :
    {k : Nat} → (Fin k → Fin n) → (Fin k → Fin n) → Circuit n 1
  | 0, _, _ => Circuit.select (fun _ => z)
  | k + 1, a, b =>
    ((parityCircuit z (fun i => a i.castSucc) (fun i => b i.castSucc)).fanout
      (Circuit.and.relabel (fun i => if i = 0 then a (Fin.last k) else b (Fin.last k)))).comp
        Circuit.xor

@[simp] theorem parityCircuit_eval {n k : Nat} (z : Fin n)
    (a b : Fin k → Fin n) (x : Bits n) (hz : x z = false) :
    (parityCircuit z a b).eval x 0 = parityFold (x ∘ a) (x ∘ b) := by
  induction k with
  | zero => simp [parityCircuit, parityFold, hz]
  | succ k ih =>
    simp [parityCircuit, Fin.append, Fin.addCases, Function.comp_def, ih, parityFold]


@[simp] theorem parityCircuit_gates {n k : Nat} (z : Fin n) (a b : Fin k → Fin n) :
    (parityCircuit z a b).gates = 6 * k := by
  induction k with
  | zero => simp [parityCircuit]
  | succ k ih => simp [parityCircuit, ih]; omega

/-- Accept exactly the all-zero probe, including the unique empty probe. -/
def zeroProbeCircuit (κ Lw : Nat) : Circuit (inputs κ Lw + 2) 1 :=
  Circuit.all (one (inputs κ Lw)) (fun i : Fin Lw =>
    Circuit.not.relabel (fun _ => (probeSlot (κ := κ) i).castAdd 2))

@[simp] theorem zeroProbeCircuit_eval (κ Lw : Nat) (x : Bits (inputs κ Lw)) :
    (zeroProbeCircuit κ Lw).eval (pinned x) 0 = true ↔ probe x = (fun _ => false) := by
  rw [zeroProbeCircuit, Circuit.eval_all _ _ _ (pinned_one x)]
  simp only [Circuit.eval_relabel, Circuit.eval_not, Function.comp_apply, pinned_left,
    Bool.not_eq_true']
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

@[simp] theorem zeroProbeCircuit_gates (κ Lw : Nat) :
    (zeroProbeCircuit κ Lw).gates = 3 * Lw := by
  simp [zeroProbeCircuit]
  omega

/-- The message is selected only when the probe is zero. It is not XORed
with the parity on a nonzero probe. -/
def payloadCircuit (κ Lw : Nat) : Circuit (inputs κ Lw + 2) 1 :=
  ((zeroProbeCircuit κ Lw).fanout
    ((Circuit.select (fun _ : Fin 1 => (messageSlot κ Lw).castAdd 2)).fanout
      (parityCircuit (zero (inputs κ Lw))
        (fun i : Fin Lw => (witnessSlot (κ := κ) i).castAdd 2)
        (fun i : Fin Lw => (probeSlot (κ := κ) i).castAdd 2)))).comp Circuit.mux

@[simp] theorem payloadCircuit_eval (κ Lw : Nat) (x : Bits (inputs κ Lw)) :
    (payloadCircuit κ Lw).eval (pinned x) 0 =
      if probe x = (fun _ => false) then x (messageSlot κ Lw) else KE.parity (witness x) (probe x) := by
  have hm (s a b : Circuit (inputs κ Lw + 2) 1) :
      ((s.fanout (a.fanout b)).comp Circuit.mux).eval (pinned x) 0 =
        if s.eval (pinned x) 0 then a.eval (pinned x) 0 else b.eval (pinned x) 0 := by
    simp [Fin.append, Fin.addCases]
  rw [payloadCircuit, hm]
  simp only [Circuit.eval_select, Function.comp_apply, pinned_left]
  rw [parityCircuit_eval _ _ _ _ (pinned_zero x)]
  have ha : (pinned x ∘ fun i : Fin Lw => (witnessSlot (κ := κ) i).castAdd 2) = witness x := by
    funext i; simp [witness]
  have hb : (pinned x ∘ fun i : Fin Lw => (probeSlot (κ := κ) i).castAdd 2) = probe x := by
    funext i; simp [probe]
  rw [ha, hb, parityFold_eq_parity]
  simp only [zeroProbeCircuit_eval]

@[simp] theorem payloadCircuit_gates (κ Lw : Nat) :
    (payloadCircuit κ Lw).gates = 9 * Lw + 8 := by
  simp [payloadCircuit]
  omega

/-- Statement, witness, zero, one as required by the verifier DAG. -/
def verifierMap (κ Lw : Nat) : Fin (κ + (Lw + 2)) → Fin (inputs κ Lw + 2) :=
  Fin.addCases (fun i => (statementSlot i).castAdd 2)
    (Fin.addCases (fun i => (witnessSlot i).castAdd 2) (fun i => i.natAdd (inputs κ Lw)))

@[simp] theorem verifierMap_eval (κ Lw : Nat) (x : Bits (inputs κ Lw)) :
    pinned x ∘ verifierMap κ Lw = Compiler.evaluatorInputs (statement x) (witness x) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [verifierMap, Compiler.evaluatorInputs, statement, Function.comp_def]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;>
      simp [verifierMap, Compiler.evaluatorInputs, witness, pinned, Function.comp_def]

/-- Emit the canonical two-bit representation: invalid 00, valid 10 or 11. -/
def maskOutput : Circuit 2 2 :=
  (Circuit.select (fun _ : Fin 1 => (0 : Fin 2))).fanout Circuit.and

@[simp] theorem maskOutput_eval (x : Bits 2) :
    maskOutput.eval x = Fin.cons (x 0) (fun _ => x 0 && x 1) := by
  funext i
  fin_cases i <;> simp [maskOutput, Fin.append, Fin.addCases]
@[simp] theorem maskOutput_gates : maskOutput.gates = 2 := by simp [maskOutput]

def encodeOutput : Option Bool → Bits 2
  | none => fun _ => false
  | some b => Fin.cons true (fun _ => b)

def parseOutput (x : Bits 2) : Option Bool := if x 0 then some (x 1) else none

@[simp] theorem parseOutput_encode (v : Option Bool) : parseOutput (encodeOutput v) = v := by
  cases v <;> simp [parseOutput, encodeOutput]

/-- A real finite NAND program with exactly the original total KE inputs. -/
def selectorCircuit {κ Lw : Nat} (verifier : Circuit (κ + (Lw + 2)) 1) :
    Circuit (inputs κ Lw) 2 :=
  ((Circuit.select id).fanout (constants (messageSlot κ Lw))).comp
    (((verifier.relabel (verifierMap κ Lw)).fanout (payloadCircuit κ Lw)).comp maskOutput)

def verifierFunction {κ Lw : Nat} (verifier : Circuit (κ + (Lw + 2)) 1)
    (s : Bits κ) (w : Bits Lw) : Bool := verifier.eval (Compiler.evaluatorInputs s w) 0

@[simp] theorem selectorCircuit_gates {κ Lw : Nat}
    (verifier : Circuit (κ + (Lw + 2)) 1) :
    (selectorCircuit verifier).gates = verifier.gates + 9 * Lw + 13 := by
  simp [selectorCircuit]
  omega

/-- All-input, two-bit refinement of the original Option-valued function. -/
theorem selectorCircuit_eval {κ Lw : Nat} (verifier : Circuit (κ + (Lw + 2)) 1)
    (x : Bits (inputs κ Lw)) :
    (selectorCircuit verifier).eval x = encodeOutput (KE.totalKEFunction (verifierFunction verifier) x) := by
  simp only [selectorCircuit, Circuit.eval_comp, Circuit.eval_fanout, Circuit.eval_select,
    constants_eval, Function.comp_id]
  change maskOutput.eval (Fin.append
    ((verifier.relabel (verifierMap κ Lw)).eval (pinned x))
    ((payloadCircuit κ Lw).eval (pinned x))) = _
  rw [maskOutput_eval, Circuit.eval_relabel, verifierMap_eval]
  change (Fin.cons (verifierFunction verifier (statement x) (witness x))
    (fun _ : Fin 1 => verifierFunction verifier (statement x) (witness x) &&
      (payloadCircuit κ Lw).eval (pinned x) 0) : Bits 2) = _
  rw [payloadCircuit_eval]
  change _ = encodeOutput (if verifierFunction verifier (statement x) (witness x) then
    some (if probe x = (fun _ => false) then x (messageSlot κ Lw) else KE.parity (witness x) (probe x))
    else none)
  cases hv : verifierFunction verifier (statement x) (witness x) <;>
    simp [encodeOutput]
  funext i
  fin_cases i <;> rfl

/-- This equality directly supplies the `hgraph` argument of
`KE.exists_common_query_endpoints`. -/
theorem selectorCircuit_hgraph {κ Lw : Nat} (verifier : Circuit (κ + (Lw + 2)) 1) :
    (fun x => parseOutput ((selectorCircuit verifier).eval x)) =
      KE.totalKEFunction (verifierFunction verifier) := by
  funext x
  rw [selectorCircuit_eval, parseOutput_encode]

/-- Any independently verified public verifier cap lifts with linear overhead. -/
theorem selectorCircuit_gates_le {κ Lw cap : Nat}
    (verifier : Circuit (κ + (Lw + 2)) 1) (hcap : verifier.gates ≤ cap) :
    (selectorCircuit verifier).gates ≤ cap + 9 * Lw + 13 := by
  rw [selectorCircuit_gates]
  omega

end NuSeal.KESelectorCircuit
