import Theoretical.Circuits.UniversalNandExpr

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# A common polynomial-size NAND evaluator with descriptor bits as inputs

The graph depends only on the public input/gate capacity. Fixed-array muxes
select wire values, and explicit Boolean circuitry checks all one-hot indices
and their chronological bounds. Both well-formed code and malformed descriptors
have proved semantics. This closes a concrete bounded NAND-code representation,
not the separate refinement of an unspecified primitive machine or serializer.
-/
namespace NuSeal.UniversalNand
open Compiler NandArithmetic

abbrev inputCount (n t : Nat) := descriptionBits n t + (n + 2)
abbrev stateCount (n t : Nat) := inputCount n t + (wireCount n t + 1)

def baseSlot {n t : Nat} (i : Fin (inputCount n t)) : Fin (stateCount n t) :=
  i.castAdd (wireCount n t + 1)

def valueSlot {n t : Nat} (i : Fin (wireCount n t)) : Fin (stateCount n t) :=
  (i.castAdd 1).natAdd (inputCount n t)

def validSlot (n t : Nat) : Fin (stateCount n t) :=
  ((0 : Fin 1).natAdd (wireCount n t)).natAdd (inputCount n t)

def stateZero (n t : Nat) : Fin (stateCount n t) := baseSlot (zeroSlot (descriptionBits n t) n)
def stateOne (n t : Nat) : Fin (stateCount n t) := baseSlot (oneSlot (descriptionBits n t) n)

def codeSlot {n t : Nat} (i : Fin (descriptionBits n t)) : Fin (stateCount n t) :=
  baseSlot (descriptorSlot i)

def packed {n t : Nat} (code : Fin (descriptionBits n t) → Bool) (x : Fin n → Bool)
    (values : Fin (wireCount n t) → Bool) (valid : Bool) : Fin (stateCount n t) → Bool :=
  Fin.append (evaluatorInputs code x) (Fin.append values (fun _ : Fin 1 => valid))

@[simp] theorem packed_base {n t : Nat} (code : Fin (descriptionBits n t) → Bool)
    (x : Fin n → Bool) (values : Fin (wireCount n t) → Bool) (valid : Bool)
    (i : Fin (inputCount n t)) : packed code x values valid (baseSlot i) = evaluatorInputs code x i := by
  simp [packed, baseSlot]

@[simp] theorem packed_value {n t : Nat} (code : Fin (descriptionBits n t) → Bool)
    (x : Fin n → Bool) (values : Fin (wireCount n t) → Bool) (valid : Bool)
    (i : Fin (wireCount n t)) : packed code x values valid (valueSlot i) = values i := by
  simp [packed, valueSlot]

@[simp] theorem packed_valid {n t : Nat} (code : Fin (descriptionBits n t) → Bool)
    (x : Fin n → Bool) (values : Fin (wireCount n t) → Bool) (valid : Bool) :
    packed code x values valid (validSlot n t) = valid := by simp [packed, validSlot]

@[simp] theorem packed_zero {n t : Nat} (code : Fin (descriptionBits n t) → Bool)
    (x : Fin n → Bool) (values : Fin (wireCount n t) → Bool) (valid : Bool) :
    packed code x values valid (stateZero n t) = false := by simp [stateZero]

@[simp] theorem packed_one {n t : Nat} (code : Fin (descriptionBits n t) → Bool)
    (x : Fin n → Bool) (values : Fin (wireCount n t) → Bool) (valid : Bool) :
    packed code x values valid (stateOne n t) = true := by simp [stateOne]

@[simp] theorem packed_code {n t : Nat} (code : Fin (descriptionBits n t) → Bool)
    (x : Fin n → Bool) (values : Fin (wireCount n t) → Bool) (valid : Bool)
    (i : Fin (descriptionBits n t)) : packed code x values valid (codeSlot i) = code i := by
  simp [codeSlot]

def newValueExpr {n t : Nat} (j : Fin t) : Expr (stateCount n t) :=
  .nand (selectExpr (fun i => codeSlot (leftSlot j i)) valueSlot)
    (selectExpr (fun i => codeSlot (rightSlot j i)) valueSlot)

def newValidExpr {n t : Nat} (j : Fin t) : Expr (stateCount n t) :=
  .conj (.var (validSlot n t))
    (.conj (validExpr (fun i => codeSlot (leftSlot j i)) (n + j.val))
      (validExpr (fun i => codeSlot (rightSlot j i)) (n + j.val)))

def initialCircuit (n t : Nat) : Circuit (inputCount n t) (stateCount n t) :=
  Circuit.select (Fin.addCases id (Fin.addCases
    (fun i => if h : i.val < n then secretSlot ⟨i.val, h⟩ else zeroSlot (descriptionBits n t) n)
    (fun _ => oneSlot (descriptionBits n t) n)))

@[simp] theorem initialCircuit_gates (n t : Nat) : (initialCircuit n t).gates = 0 := rfl

theorem initialCircuit_eval {n t : Nat} (code : Fin (descriptionBits n t) → Bool)
    (x : Fin n → Bool) :
    (initialCircuit n t).eval (evaluatorInputs code x) = packed code x (initial x) true := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [initialCircuit, Circuit.eval_select, packed]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [initialCircuit, Circuit.eval_select, Function.comp_apply,
        Fin.addCases_right, Fin.addCases_left, packed, Fin.append_right, Fin.append_left]
      split <;> simp [initial, *]
    · simp [initialCircuit, packed]

/-- Rewire old slots and the two freshly computed outputs to a fixed state width. -/
def stageWiring {n t : Nat} (j : Fin t) : Fin (stateCount n t) → Fin (stateCount n t + 2) :=
  Fin.addCases (fun i => (baseSlot i).castAdd 2)
    (Fin.addCases (fun i => if i = gateWire j then (0 : Fin 2).natAdd (stateCount n t)
      else (valueSlot i).castAdd 2) (fun _ => (1 : Fin 2).natAdd (stateCount n t)))

def stageCircuit {n t : Nat} (j : Fin t) : Circuit (stateCount n t) (stateCount n t) :=
  ((Circuit.select id).fanout
    (((newValueExpr j).compile (stateZero n t) (stateOne n t)).fanout
      ((newValidExpr j).compile (stateZero n t) (stateOne n t)))).comp
    (Circuit.select (stageWiring j))

theorem newValueExpr_eval {n t : Nat} (j : Fin t)
    (code : Fin (descriptionBits n t) → Bool) (x : Fin n → Bool)
    (values : Fin (wireCount n t) → Bool) (valid : Bool) :
    (newValueExpr j).eval (packed code x values valid) =
      !(select ((Descriptor.ofBits code).left j) values &&
        select ((Descriptor.ofBits code).right j) values) := by
  simp [newValueExpr, Expr.eval, Function.comp_def, Descriptor.ofBits]

theorem newValidExpr_eval {n t : Nat} (j : Fin t)
    (code : Fin (descriptionBits n t) → Bool) (x : Fin n → Bool)
    (values : Fin (wireCount n t) → Bool) (valid : Bool) :
    (newValidExpr j).eval (packed code x values valid) =
      (valid && (selectorValid ((Descriptor.ofBits code).left j) (n + j.val) &&
        selectorValid ((Descriptor.ofBits code).right j) (n + j.val))) := by
  simp [newValidExpr, Expr.eval, Function.comp_def, Descriptor.ofBits]

theorem stageCircuit_eval {n t : Nat} (j : Fin t)
    (code : Fin (descriptionBits n t) → Bool) (x : Fin n → Bool)
    (values : Fin (wireCount n t) → Bool) (valid : Bool) :
    (stageCircuit j).eval (packed code x values valid) =
      packed code x
        (Function.update values (gateWire j)
          (!(select ((Descriptor.ofBits code).left j) values &&
            select ((Descriptor.ofBits code).right j) values)))
        (valid && (selectorValid ((Descriptor.ofBits code).left j) (n + j.val) &&
          selectorValid ((Descriptor.ofBits code).right j) (n + j.val))) := by
  have hn : ((newValueExpr j).compile (stateZero n t) (stateOne n t)).eval
      (packed code x values valid) = fun _ =>
        !(select ((Descriptor.ofBits code).left j) values &&
          select ((Descriptor.ofBits code).right j) values) := by
    funext k
    rw [Expr.compile_eval _ _ _ _ (packed_zero ..) (packed_one ..), newValueExpr_eval]
  have hv : ((newValidExpr j).compile (stateZero n t) (stateOne n t)).eval
      (packed code x values valid) = fun _ =>
        (valid && (selectorValid ((Descriptor.ofBits code).left j) (n + j.val) &&
          selectorValid ((Descriptor.ofBits code).right j) (n + j.val))) := by
    funext k
    rw [Expr.compile_eval _ _ _ _ (packed_zero ..) (packed_one ..), newValidExpr_eval]
  funext i
  simp only [stageCircuit, Circuit.eval_comp, Circuit.eval_select, Circuit.eval_fanout,
    Function.comp_apply, Function.comp_id, hn, hv]
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simp [stageWiring, packed, baseSlot]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simp only [stageWiring, Fin.addCases_right, Fin.addCases_left]
      by_cases hk : k = gateWire j
      · subst k
        simp only []
        change _ = packed code x _ _ (valueSlot (gateWire j))
        rw [packed_value, Function.update_self]
        simp [Fin.append, Fin.addCases]
      · simp [hk, packed, valueSlot]
    · simp [stageWiring, packed, Fin.append, Fin.addCases]

def validPrefix {n t : Nat} (d : Descriptor n t) : (s : Nat) → s ≤ t → Bool
  | 0, _ => true
  | s + 1, h => validPrefix d s (by omega) &&
    (selectorValid (d.left ⟨s, by omega⟩) (n + s) &&
     selectorValid (d.right ⟨s, by omega⟩) (n + s))

def prefixCircuit (n t : Nat) : (s : Nat) → s ≤ t → Circuit (inputCount n t) (stateCount n t)
  | 0, _ => initialCircuit n t
  | s + 1, h => (prefixCircuit n t s (by omega)).comp (stageCircuit ⟨s, by omega⟩)

theorem prefixCircuit_eval {n t : Nat} (code : Fin (descriptionBits n t) → Bool)
    (x : Fin n → Bool) (s : Nat) (h : s ≤ t) :
    (prefixCircuit n t s h).eval (evaluatorInputs code x) =
      packed code x (runPrefix (Descriptor.ofBits code) x s h)
        (validPrefix (Descriptor.ofBits code) s h) := by
  induction s with
  | zero => exact initialCircuit_eval code x
  | succ s ih =>
    rw [prefixCircuit, Circuit.eval_comp, ih, stageCircuit_eval]
    rfl

def outputExpr (n t : Nat) : Expr (stateCount n t) :=
  .conj (.var (validSlot n t))
    (.conj (validExpr (fun i => codeSlot (outputSlot i)) (wireCount n t))
      (selectExpr (fun i => codeSlot (outputSlot i)) valueSlot))

def universalCircuit (n t : Nat) : Circuit (inputCount n t) 1 :=
  (prefixCircuit n t t (Nat.le_refl t)).comp ((outputExpr n t).compile (stateZero n t) (stateOne n t))

/-- The program and output depend only on capacity, never on descriptor values. -/
def graph (n t : Nat) : EvaluatorGraph (descriptionBits n t) n (universalCircuit n t).wires :=
  ⟨(universalCircuit n t).program, (universalCircuit n t).output 0⟩

theorem validPrefix_iff {n t : Nat} (d : Descriptor n t) (s : Nat) (h : s ≤ t) :
    validPrefix d s h = true ↔ ∀ j : Fin t, j.val < s →
      (selectorValid (d.left j) (n + j.val) &&
        selectorValid (d.right j) (n + j.val)) = true := by
  induction s with
  | zero => simp [validPrefix]
  | succ s ih =>
    rw [validPrefix, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hp, hl⟩ j hj
      by_cases hs : j.val < s
      · exact hp j hs
      · have he : j = ⟨s, by omega⟩ := by apply Fin.ext; change j.val = s; omega
        rw [he]
        exact hl
    · intro hp
      exact ⟨fun j hj => hp j (by omega), hp ⟨s, by omega⟩ (by simp)⟩

theorem validPrefix_full {n t : Nat} (d : Descriptor n t) :
    validPrefix d t (Nat.le_refl t) = (List.finRange t).all (fun j =>
      selectorValid (d.left j) (n + j.val) && selectorValid (d.right j) (n + j.val)) := by
  apply Bool.eq_iff_iff.mpr
  rw [validPrefix_iff]
  simp only [List.all_eq_true, List.mem_finRange, forall_true_left]
  exact ⟨fun h j => h j j.isLt, fun h j _ => h j⟩

/-- Exact total semantics for every bitstring, including malformed descriptions. -/
theorem universalCircuit_eval {n t : Nat} (code : Fin (descriptionBits n t) → Bool)
    (x : Fin n → Bool) (i : Fin 1) :
    (universalCircuit n t).eval (evaluatorInputs code x) i = (Descriptor.ofBits code).eval x := by
  rw [universalCircuit, Circuit.eval_comp, prefixCircuit_eval,
    Expr.compile_eval _ _ _ _ (packed_zero ..) (packed_one ..)]
  simp [outputExpr, Expr.eval, Function.comp_def, validPrefix_full,
    Descriptor.eval, Descriptor.valid, Descriptor.ofBits, Bool.and_assoc]

/-- The common graph is an explicit finite NAND DAG, with a proved evaluator. -/
theorem graph_eval {n t : Nat} (code : Fin (descriptionBits n t) → Bool) (x : Fin n → Bool) :
    (graph n t).eval code x = (Descriptor.ofBits code).eval x :=
  universalCircuit_eval code x 0

/-- Exact simulation of every program in the stated bounded NAND-code class. -/
theorem graph_serialize_eval {n t : Nat} (c : Code n t) (x : Fin n → Bool) :
    (graph n t).eval c.serialize.bits x = c.eval x := by
  rw [graph_eval, Descriptor.ofBits_bits, Code.serialize_eval]

/-- Invalid wire references and invalid encodings reject in the actual DAG. -/
theorem graph_reject_invalid {n t : Nat} (code : Fin (descriptionBits n t) → Bool)
    (x : Fin n → Bool) (h : (Descriptor.ofBits code).valid = false) :
    (graph n t).eval code x = false := by
  rw [graph_eval, Descriptor.reject_invalid _ _ h]

def selectorBudget (w : Nat) := w * (3 * w + 3)
def stageBudget (w : Nat) := 2 * selectorBudget w + 10 * w + 5
def outputBudget (w : Nat) := selectorBudget w + 5 * w + 4

theorem newValueExpr_cost {n t : Nat} (j : Fin t) :
    (newValueExpr (n := n) j).cost ≤ 10 * wireCount n t + 1 := by
  have hl := selectExpr_cost (fun i => codeSlot (leftSlot (n := n) j i)) valueSlot
  have hr := selectExpr_cost (fun i => codeSlot (rightSlot (n := n) j i)) valueSlot
  simp only [newValueExpr, Expr.cost]
  omega

theorem newValidExpr_cost {n t : Nat} (j : Fin t) :
    (newValidExpr (n := n) j).cost ≤ 2 * selectorBudget (wireCount n t) + 4 := by
  have hl := validExpr_cost (fun i => codeSlot (leftSlot (n := n) j i)) (n + j.val)
  have hr := validExpr_cost (fun i => codeSlot (rightSlot (n := n) j i)) (n + j.val)
  simp only [newValidExpr, Expr.cost]
  unfold selectorBudget
  omega

theorem stageCircuit_gates {n t : Nat} (j : Fin t) :
    (stageCircuit (n := n) j).gates ≤ stageBudget (wireCount n t) := by
  simp only [stageCircuit, Circuit.gates_comp, Circuit.gates_select,
    Circuit.gates_fanout, Expr.compile_gates, Nat.zero_add, Nat.add_zero]
  have hn := newValueExpr_cost (n := n) j
  have hv := newValidExpr_cost (n := n) j
  unfold stageBudget
  omega

theorem prefixCircuit_gates (n t s : Nat) (h : s ≤ t) :
    (prefixCircuit n t s h).gates ≤ s * stageBudget (wireCount n t) := by
  induction s with
  | zero => simp [prefixCircuit]
  | succ s ih =>
    rw [prefixCircuit, Circuit.gates_comp]
    have hp := ih (by omega)
    have hs := stageCircuit_gates (n := n) (⟨s, by omega⟩ : Fin t)
    nlinarith

theorem outputExpr_cost (n t : Nat) :
    (outputExpr n t).cost ≤ outputBudget (wireCount n t) := by
  have hv := validExpr_cost (fun i => codeSlot (outputSlot (n := n) (t := t) i)) (wireCount n t)
  have hs := selectExpr_cost (fun i => codeSlot (outputSlot (n := n) (t := t) i)) valueSlot
  simp only [outputExpr, Expr.cost]
  unfold outputBudget selectorBudget
  omega

/-- Polynomial gate bound; neither descriptor values nor secret bits occur. -/
theorem universalCircuit_gates (n t : Nat) :
    (universalCircuit n t).gates ≤
      t * (6 * (n + t)^2 + 16 * (n + t) + 5) +
        (3 * (n + t)^2 + 8 * (n + t) + 4) := by
  rw [universalCircuit, Circuit.gates_comp, Expr.compile_gates]
  have hp := prefixCircuit_gates n t t (Nat.le_refl t)
  have ho := outputExpr_cost n t
  have hsum := Nat.add_le_add hp ho
  unfold stageBudget outputBudget selectorBudget wireCount at hsum
  convert hsum using 1; ring

/-- Wire bound follows from actual gate syntax, not an independent cost claim. -/
theorem universalCircuit_wires (n t : Nat) :
    (universalCircuit n t).wires ≤ inputCount n t +
      (t * (6 * (n + t)^2 + 16 * (n + t) + 5) +
        (3 * (n + t)^2 + 8 * (n + t) + 4)) := by
  have hw := (universalCircuit n t).program.wire_count
  have hg := universalCircuit_gates n t
  change (universalCircuit n t).wires = inputCount n t + (universalCircuit n t).gates at hw
  omega

/-- The original scalar compiler now has a concrete common evaluator for this
representation, and its extracted witness contains only the secret input. -/
theorem scalar_comp_iff_code_accepts {n t : Nat} (c : Code n t)
    (N : Nat) (bits : List Bool) :
    (∃ v : ((graph n t).pinned c.serialize.bits).ScalarAnswer N,
      ((graph n t).pinned c.serialize.bits).RawScalarComp N bits v) ↔
        ∃ x : Fin n → Bool, c.eval x = true := by
  rw [(graph n t).scalar_comp_iff_accepts]
  simp only [graph_serialize_eval]

end NuSeal.UniversalNand
