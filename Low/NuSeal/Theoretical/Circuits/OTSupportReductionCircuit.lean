import Theoretical.Primitives.OTSupportReduction

/-!
# A common polynomial NAND circuit for the support verifier

The topology depends only on tape/key widths and the public gate capacity.
All first-message code bits and the challenge key are input data. The small
header front end checks the advertised arities/capacity before this graph.
-/
namespace NuSeal.OTSupportReduction
open UniversalNand NandArithmetic Compiler GarblingCircuit
open scoped BigOperators

/-- Explicit validator independent of the evaluated output bit: an invalid
code cannot pass merely because the requested key bit is zero. -/
def validityExpr (n t : Nat) : Expr (inputCount n t) :=
  .conj (Expr.all ((List.finRange t).map (fun j =>
    .conj (validExpr (fun i => descriptorSlot (leftSlot j i)) (n + j.val))
      (validExpr (fun i => descriptorSlot (rightSlot j i)) (n + j.val)))))
    (validExpr (fun i => descriptorSlot (outputSlot i)) (wireCount n t))

theorem validityExpr_eval {n t : Nat} (code : Bits (descriptionBits n t)) (x : Bits n) :
    (validityExpr n t).eval (evaluatorInputs code x) = (Descriptor.ofBits code).valid := by
  simp [validityExpr, Expr.eval, validExpr_eval, Descriptor.valid, Descriptor.ofBits,
    Function.comp_def]

def validityBudget (n t : Nat) : Nat :=
  t * (2 * selectorBudget (n + t) + 4) + selectorBudget (n + t) + 2

theorem validityExpr_cost (n t : Nat) : (validityExpr n t).cost ≤ validityBudget n t := by
  have hall := Expr.cost_all_le (n := inputCount n t) ((List.finRange t).map (fun j =>
    Expr.conj (validExpr (fun i => descriptorSlot (leftSlot j i)) (n + j.val))
      (validExpr (fun i => descriptorSlot (rightSlot j i)) (n + j.val))))
      (2 * selectorBudget (n + t) + 2) (by
    intro e he
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    have hl := validExpr_cost (n := inputCount n t) (fun i => descriptorSlot (leftSlot (n := n) j i)) (n + j.val)
    have hr := validExpr_cost (n := inputCount n t) (fun i => descriptorSlot (rightSlot (n := n) j i)) (n + j.val)
    change _ ≤ _
    dsimp [Expr.cost]
    dsimp [selectorBudget, wireCount] at *
    omega)
  have hout := validExpr_cost (n := inputCount n t) (fun i => descriptorSlot (outputSlot (n := n) (t := t) i))
    (wireCount n t)
  simp only [List.length_map, List.length_finRange] at hall
  dsimp [validityExpr, Expr.cost, validityBudget, selectorBudget, wireCount] at *
  norm_num only [Nat.add_assoc] at hall
  omega

def validityCircuit (n t : Nat) : Circuit (inputCount n t) 1 :=
  (validityExpr n t).compile (zeroSlot (descriptionBits n t) n) (oneSlot (descriptionBits n t) n)

theorem validityCircuit_eval {n t : Nat} (code : Bits (descriptionBits n t)) (x : Bits n) :
    (validityCircuit n t).eval (evaluatorInputs code x) 0 = (Descriptor.ofBits code).valid := by
  rw [validityCircuit, Expr.compile_eval _ _ _ _ (evaluatorInputs_zero ..) (evaluatorInputs_one ..)]
  exact validityExpr_eval code x

theorem validityCircuit_gates (n t : Nat) : (validityCircuit n t).gates ≤ validityBudget n t := by
  simpa [validityCircuit] using validityExpr_cost n t

def publicBits (r k cap : Nat) : Nat := k * descriptionBits (1 + r) cap + k

def codePublicSlot {r k cap : Nat} (i : Fin k) (j : Fin (descriptionBits (1 + r) cap)) :
    Fin (publicBits r k cap) := (finProdFinEquiv (i, j)).castAdd k

def keyPublicSlot {r k cap : Nat} (i : Fin k) : Fin (publicBits r k cap) :=
  i.natAdd (k * descriptionBits (1 + r) cap)

def publicInput {r k cap : Nat} (x : Instance r k cap) : Bits (publicBits r k cap) :=
  Fin.append (fun p => x.code (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) x.key

@[simp] theorem publicInput_code {r k cap : Nat} (x : Instance r k cap) (i : Fin k)
    (j : Fin (descriptionBits (1 + r) cap)) : publicInput x (codePublicSlot i j) = x.code i j := by
  simp only [publicInput, codePublicSlot, Fin.append_left, Equiv.symm_apply_apply]

@[simp] theorem publicInput_key {r k cap : Nat} (x : Instance r k cap) (i : Fin k) :
    publicInput x (keyPublicSlot i) = x.key i := by simp [publicInput, keyPublicSlot]

/-- Fixed wiring for code coordinate i, zero choice, receiver tape, and constants. -/
def coordinateWiring {r k cap : Nat} (i : Fin k) :
    Fin (inputCount (1 + r) cap) → Fin (publicBits r k cap + (r + 2)) :=
  Fin.addCases (fun j => descriptorSlot (codePublicSlot i j))
    (Fin.addCases
      (Fin.addCases (fun _ : Fin 1 => zeroSlot (publicBits r k cap) r)
        (fun j : Fin r => secretSlot j))
      (fun j : Fin 2 => (j.natAdd r).natAdd (publicBits r k cap)))

theorem coordinateWiring_inputs {r k cap : Nat} (x : Instance r k cap)
    (tape : Bits r) (i : Fin k) :
    evaluatorInputs (publicInput x) tape ∘ coordinateWiring i =
      evaluatorInputs (x.code i) (Fin.append (fun _ : Fin 1 => false) tape) := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp [coordinateWiring, evaluatorInputs, descriptorSlot]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp [coordinateWiring, evaluatorInputs, zeroSlot, secretSlot]
    · simp [coordinateWiring, evaluatorInputs]

def coordinateCircuit (r k cap : Nat) (i : Fin k) :
    Circuit (publicBits r k cap + (r + 2)) 1 :=
  (((validityCircuit (1 + r) cap).relabel (coordinateWiring i)).fanout
    (equalBit ((universalCircuit (1 + r) cap).relabel (coordinateWiring i))
      (Circuit.select (fun _ => descriptorSlot (keyPublicSlot i))))).comp Circuit.and

theorem coordinateCircuit_eval {r k cap : Nat} (x : Instance r k cap)
    (tape : Bits r) (i : Fin k) :
    (coordinateCircuit r k cap i).eval (evaluatorInputs (publicInput x) tape) 0 = true ↔
      (Descriptor.ofBits (x.code i)).valid = true ∧
        (Descriptor.ofBits (x.code i)).eval
          (Fin.append (fun _ : Fin 1 => false) tape) = x.key i := by
  simp only [coordinateCircuit, Circuit.eval_andPair, Bool.and_eq_true]
  simp only [equalBit_eval, Circuit.eval_relabel, coordinateWiring_inputs,
    validityCircuit_eval, universalCircuit_eval, Circuit.eval_select,
    Function.comp_apply, evaluatorInputs_descriptor, publicInput_key]

def supportCircuit (r k cap : Nat) : Circuit (publicBits r k cap + (r + 2)) 1 :=
  Circuit.all (oneSlot (publicBits r k cap) r) (coordinateCircuit r k cap)

/-- Executable code-validation/evaluation/equality semantics for every raw input. -/
theorem supportCircuit_eval {r k cap : Nat} (x : Instance r k cap) (tape : Bits r) :
    (supportCircuit r k cap).eval (evaluatorInputs (publicInput x) tape) 0 = true ↔
      (∀ i, (Descriptor.ofBits (x.code i)).valid = true) ∧
      (∀ i, (Descriptor.ofBits (x.code i)).eval
        (Fin.append (fun _ : Fin 1 => false) tape) = x.key i) := by
  rw [supportCircuit, Circuit.eval_all _ _ _ (evaluatorInputs_one ..)]
  simp only [coordinateCircuit_eval, forall_and]

theorem verify_iff_header_and_circuit {r k cap : Nat} (x : Instance r k cap) (tape : Bits r) :
    verify x tape = true ↔ x.headerValid = true ∧
      (supportCircuit r k cap).eval (evaluatorInputs (publicInput x) tape) 0 = true := by
  rw [verify_iff, supportCircuit_eval]
  simp [Instance.headerValid]

/-- The polynomial budget is the actual NAND gate bound, not a free runtime
certificate. Code bits may be arbitrary; graph size never depends on them. -/
def supportCircuitBudget (r k cap : Nat) : Nat :=
  k * (validityBudget (1 + r) cap +
    (cap * (6 * (1 + r + cap)^2 + 16 * (1 + r + cap) + 5) +
      (3 * (1 + r + cap)^2 + 8 * (1 + r + cap) + 4)) + 9)

theorem supportCircuit_gates (r k cap : Nat) :
    (supportCircuit r k cap).gates ≤ supportCircuitBudget r k cap := by
  rw [supportCircuit, Circuit.gates_all]
  have hc : ∀ i : Fin k, (coordinateCircuit r k cap i).gates ≤
      validityBudget (1 + r) cap +
        (cap * (6 * (1 + r + cap)^2 + 16 * (1 + r + cap) + 5) +
          (3 * (1 + r + cap)^2 + 8 * (1 + r + cap) + 4)) + 7 := by
    intro i
    have hv := validityCircuit_gates (1 + r) cap
    have hu := universalCircuit_gates (1 + r) cap
    simp [coordinateCircuit]
    omega
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hc i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  dsimp [supportCircuitBudget]
  nlinarith

end NuSeal.OTSupportReduction
