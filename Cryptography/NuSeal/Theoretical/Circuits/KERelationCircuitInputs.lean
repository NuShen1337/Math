import Theoretical.Primitives.KEStatementEncodingPadded
import Theoretical.Source.SourceCircuit

set_option backward.isDefEq.respectTransparency false

/-! # NAND validation of raw KE inputs and exact witness norms -/
set_option maxHeartbeats 4000000

namespace NuSeal.KERelationCircuit
open NandArithmetic KEStatementEncoding
open scoped BigOperators

abbrev inputs (p : Layout) (κ : Nat) : Nat :=
  κ + (KEWitnessEncoding.witnessLength p.coefficients p.radius + 2)

def rawInputs (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) : Fin (inputs p κ) → Bool :=
  Fin.append bits (Fin.append ω (fun i : Fin 2 => i.val == 1))

def statementIndex (p : Layout) {κ : Nat} (i : Fin κ) : Fin (inputs p κ) :=
  i.castAdd (KEWitnessEncoding.witnessLength p.coefficients p.radius + 2)
def witnessIndex (p : Layout) (κ : Nat)
    (i : Fin (KEWitnessEncoding.witnessLength p.coefficients p.radius)) : Fin (inputs p κ) :=
  (i.castAdd 2).natAdd κ
def constantIndex (p : Layout) (κ : Nat) (i : Fin 2) : Fin (inputs p κ) :=
  (i.natAdd (KEWitnessEncoding.witnessLength p.coefficients p.radius)).natAdd κ
def one (p : Layout) (κ : Nat) : Fin (inputs p κ) := constantIndex p κ 1
def zero (p : Layout) (κ : Nat) : Fin (inputs p κ) := constantIndex p κ 0

@[simp] theorem rawInputs_statement (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) (i : Fin κ) :
    rawInputs p bits ω (statementIndex p i) = bits i := by
  simp [rawInputs, statementIndex]
@[simp] theorem rawInputs_witness (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius)
    (i : Fin (KEWitnessEncoding.witnessLength p.coefficients p.radius)) :
    rawInputs p bits ω (witnessIndex p κ i) = ω i := by
  simp [rawInputs, witnessIndex]
@[simp] theorem rawInputs_one (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) :
    rawInputs p bits ω (one p κ) = true := by
  simp [rawInputs, one, constantIndex]
@[simp] theorem rawInputs_zero (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) :
    rawInputs p bits ω (zero p κ) = false := by
  simp [rawInputs, zero, constantIndex]

def statementCircuit (p : Layout) (κ : Nat) : Circuit (inputs p κ) κ :=
  Circuit.select (statementIndex p)
def witnessCircuit (p : Layout) (κ : Nat) :
    Circuit (inputs p κ) (KEWitnessEncoding.witnessLength p.coefficients p.radius) :=
  Circuit.select (witnessIndex p κ)

@[simp] theorem statementCircuit_eval (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) :
    (statementCircuit p κ).eval (rawInputs p bits ω) = bits := by
  funext i; simp [statementCircuit]
@[simp] theorem witnessCircuit_eval (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) :
    (witnessCircuit p κ).eval (rawInputs p bits ω) = ω := by
  funext i; simp [witnessCircuit]

/-- Raw parser reads are total even when the public capacity is undersized. -/
def rawBitIndex (p : Layout) (κ : Nat) (i : Fin (rawLength p)) : Fin (inputs p κ) :=
  if h : i.val < κ then statementIndex p ⟨i.val, h⟩ else zero p κ

def fieldCircuit (p : Layout) (κ : Nat) (i : Fin (fieldCount p)) :
    Circuit (inputs p κ) (fieldWidth p) :=
  Circuit.select (fun j => rawBitIndex p κ (bitIndex i j))

@[simp] theorem fieldCircuit_eval (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) (i : Fin (fieldCount p)) :
    (fieldCircuit p κ i).eval (rawInputs p bits ω) = fieldBits (rawPrefix p bits) i := by
  funext j
  simp only [fieldCircuit, Circuit.eval_select, Function.comp_apply, rawBitIndex]
  split <;> simp_all [fieldBits, rawPrefix, bitAt]

theorem fieldCircuit_value (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) (i : Fin (fieldCount p)) :
    wordValue ((fieldCircuit p κ i).eval (rawInputs p bits ω)) =
      readField (rawPrefix p bits) i := by
  rw [fieldCircuit_eval, SourceCircuitSemantics.wordValue_eq_bitVec]
  rfl

@[simp] theorem fieldCircuit_gates (p : Layout) (κ : Nat) (i : Fin (fieldCount p)) :
    (fieldCircuit p κ i).gates = 0 := rfl

/-- Drop the trailing guard, retaining the source's exact physical payload. -/
def payloadBits {k B : Nat} (ω : KEWitnessEncoding.Witness k B) :
    Fin (SourceEncoding.bitLength k 1 B) → Bool := fun i => ω i.castSucc

@[simp] theorem payloadBits_binary {k B : Nat} (ω : KEWitnessEncoding.Witness k B) :
    SourceCircuitSemantics.toBinaryWord (payloadBits ω) = KEWitnessEncoding.payload ω := rfl

/-- Relabel the existing source arithmetic and its two explicit constant slots. -/
def sourceInputMap (p : Layout) (κ : Nat) :
    Fin (SourceCircuit.inputs p.coefficients 1 p.radius) → Fin (inputs p κ) :=
  Fin.addCases (fun i => witnessIndex p κ i.castSucc) (constantIndex p κ)

@[simp] theorem sourceInputMap_eval (p : Layout) {κ : Nat} (bits : StatementBits κ)
    (ω : KEWitnessEncoding.Witness p.coefficients p.radius) :
    rawInputs p bits ω ∘ sourceInputMap p κ = SourceCircuit.rawInputs (payloadBits ω) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [sourceInputMap, SourceCircuit.rawInputs, payloadBits]
  · simp [sourceInputMap, SourceCircuit.rawInputs,
      rawInputs, constantIndex]


end NuSeal.KERelationCircuit
