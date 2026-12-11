import Theoretical.Source.SourceProgramSerializationRecord
import Theoretical.Source.SourceProgramSerializationCount

/-! # Fixed finite bit encodings of intermediate syntax records -/
namespace NuSeal.SourceProgramSerialization
open NandArithmetic UniversalNand
open scoped BigOperators

def recordLength (n k cap : Nat) : Nat :=
  (cap+1) + (2*(cap*(n+cap)) + k*(n+cap))

def recordSide (side : Bool) : Fin 2 := if side then 1 else 0

@[simp] theorem recordSide_test (side : Bool) : ((recordSide side).val == 1) = side := by
  cases side <;> rfl

def recordSizeSlot (n k cap : Nat) (i : Fin (cap+1)) : Fin (recordLength n k cap) :=
  i.castAdd (2*(cap*(n+cap)) + k*(n+cap))

def recordEdgeSlot (n k cap : Nat) (side : Bool) (j : Fin cap) (wire : Fin (n+cap)) :
    Fin (recordLength n k cap) :=
  ((finProdFinEquiv (recordSide side, finProdFinEquiv (j,wire))).castAdd (k*(n+cap))).natAdd (cap+1)

def recordOutputSlot (n k cap : Nat) (o : Fin k) (wire : Fin (n+cap)) :
    Fin (recordLength n k cap) :=
  ((finProdFinEquiv (o,wire)).natAdd (2*(cap*(n+cap)))).natAdd (cap+1)

/-- This packing is shared by Boolean records and their NAND expressions. -/
def packRecord {α : Type*} (n k cap : Nat)
    (size : Fin (cap+1) → α) (edge : Bool → Fin cap → Fin (n+cap) → α)
    (output : Fin k → Fin (n+cap) → α) : Fin (recordLength n k cap) → α :=
  Fin.append size (Fin.append
    (fun z =>
      let s := (finProdFinEquiv.symm z).1
      let jw := finProdFinEquiv.symm (finProdFinEquiv.symm z).2
      edge (s.val == 1) jw.1 jw.2)
    (fun z => output (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2))

@[simp] theorem packRecord_size {α : Type*} (n k cap : Nat) (size edge output) (i : Fin (cap+1)) :
    @packRecord α n k cap size edge output (recordSizeSlot n k cap i) = size i := by
  simp [packRecord, recordSizeSlot]

@[simp] theorem packRecord_edge {α : Type*} (n k cap : Nat) (size edge output)
    (side : Bool) (j : Fin cap) (wire : Fin (n+cap)) :
    @packRecord α n k cap size edge output (recordEdgeSlot n k cap side j wire) = edge side j wire := by
  simp only [packRecord, recordEdgeSlot, Fin.append_left, Fin.append_right,
    Equiv.symm_apply_apply, recordSide_test]

@[simp] theorem packRecord_output {α : Type*} (n k cap : Nat) (size edge output)
    (o : Fin k) (wire : Fin (n+cap)) :
    @packRecord α n k cap size edge output (recordOutputSlot n k cap o wire) = output o wire := by
  simp only [packRecord, recordOutputSlot, Fin.append_right, Equiv.symm_apply_apply]

def SyntaxRecord.bits {n k cap : Nat} (s : SyntaxRecord n k cap) : Fin (recordLength n k cap) → Bool :=
  packRecord n k cap s.size s.edge s.output

def SyntaxRecord.ofBits (n k cap : Nat) (bits : Fin (recordLength n k cap) → Bool) : SyntaxRecord n k cap where
  size i := bits (recordSizeSlot n k cap i)
  edge side j wire := bits (recordEdgeSlot n k cap side j wire)
  output o wire := bits (recordOutputSlot n k cap o wire)

@[simp] theorem SyntaxRecord.ofBits_bits {n k cap : Nat} (s : SyntaxRecord n k cap) :
    SyntaxRecord.ofBits n k cap s.bits = s := by
  apply SyntaxRecord.ext <;> funext <;> simp [SyntaxRecord.ofBits, SyntaxRecord.bits]

/-- A finite expression array has exactly the same layout as the Boolean record. -/
structure RecordExpr (input n k cap : Nat) where
  size : Fin (cap+1) → Expr input
  edge : Bool → Fin cap → Fin (n+cap) → Expr input
  output : Fin k → Fin (n+cap) → Expr input

def RecordExpr.eval {input n k cap : Nat} (e : RecordExpr input n k cap)
    (x : Fin input → Bool) : SyntaxRecord n k cap where
  size i := (e.size i).eval x
  edge side j wire := (e.edge side j wire).eval x
  output o wire := (e.output o wire).eval x

def RecordExpr.bits {input n k cap : Nat} (e : RecordExpr input n k cap) :
    Fin (recordLength n k cap) → Expr input := packRecord n k cap e.size e.edge e.output

@[simp] theorem RecordExpr.eval_bits {input n k cap : Nat} (e : RecordExpr input n k cap)
    (x : Fin input → Bool) (i : Fin (recordLength n k cap)) :
    (e.bits i).eval x = (e.eval x).bits i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [RecordExpr.bits, SyntaxRecord.bits, packRecord, RecordExpr.eval]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp [RecordExpr.bits, SyntaxRecord.bits, packRecord, RecordExpr.eval]

def RecordExpr.vars (input n k cap : Nat) (slots : Fin (recordLength n k cap) → Fin input) :
    RecordExpr input n k cap where
  size i := .var (slots (recordSizeSlot n k cap i))
  edge side j wire := .var (slots (recordEdgeSlot n k cap side j wire))
  output o wire := .var (slots (recordOutputSlot n k cap o wire))

@[simp] theorem RecordExpr.eval_vars (input n k cap : Nat)
    (slots : Fin (recordLength n k cap) → Fin input) (x : Fin input → Bool) :
    (vars input n k cap slots).eval x = SyntaxRecord.ofBits n k cap (x ∘ slots) := rfl

def boolExpr {input : Nat} (b : Bool) : Expr input := if b then .one else .zero

@[simp] theorem boolExpr_eval {input : Nat} (b : Bool) (x : Fin input → Bool) :
    (boolExpr b).eval x = b := by cases b <;> rfl

@[simp] theorem boolExpr_cost {input : Nat} (b : Bool) : (@boolExpr input b).cost = 0 := by
  cases b <;> rfl

def RecordExpr.constant {input n k cap : Nat} (s : SyntaxRecord n k cap) : RecordExpr input n k cap where
  size i := boolExpr (s.size i)
  edge side j wire := boolExpr (s.edge side j wire)
  output o wire := boolExpr (s.output o wire)

@[simp] theorem RecordExpr.eval_constant {input n k cap : Nat} (s : SyntaxRecord n k cap)
    (x : Fin input → Bool) : (@RecordExpr.constant input n k cap s).eval x = s := by
  apply SyntaxRecord.ext <;> funext <;> simp [RecordExpr.eval, RecordExpr.constant]

def RecordExpr.Bounded {input n k cap : Nat} (e : RecordExpr input n k cap) (cost : Nat) : Prop :=
  (∀ i, (e.size i).cost ≤ cost) ∧ (∀ side j wire, (e.edge side j wire).cost ≤ cost) ∧
    (∀ o wire, (e.output o wire).cost ≤ cost)

@[simp] theorem RecordExpr.vars_bounded (input n k cap : Nat)
    (slots : Fin (recordLength n k cap) → Fin input) : (vars input n k cap slots).Bounded 0 := by
  simp [Bounded, vars, Expr.cost]

@[simp] theorem RecordExpr.constant_bounded {input n k cap : Nat} (s : SyntaxRecord n k cap) :
    (@RecordExpr.constant input n k cap s).Bounded 0 := by
  simp [Bounded, constant]

theorem RecordExpr.bits_cost_le {input n k cap : Nat} (e : RecordExpr input n k cap)
    (cost : Nat) (h : e.Bounded cost) (i : Fin (recordLength n k cap)) : (e.bits i).cost ≤ cost := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [RecordExpr.bits, packRecord, Fin.append_left] using h.1 j
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [RecordExpr.bits, packRecord, Fin.append_right, Fin.append_left]
      exact h.2.1 _ _ _
    · simp only [RecordExpr.bits, packRecord, Fin.append_right]
      exact h.2.2 _ _

/-- Real NAND circuit for a finite expression record; constants are internal. -/
def RecordExpr.compile {input n k cap : Nat} (e : RecordExpr (input+2) n k cap)
    (seed : Fin input) : Circuit input (recordLength n k cap) :=
  ((Circuit.select id).fanout (KESelectorCircuit.constants seed)).comp
    (Circuit.bundle (fun i => (e.bits i).compile (KESelectorCircuit.zero input) (KESelectorCircuit.one input)))

theorem RecordExpr.compile_eval {input n k cap : Nat} (e : RecordExpr (input+2) n k cap)
    (seed : Fin input) (x : Fin input → Bool) :
    (e.compile seed).eval x = (e.eval (KESelectorCircuit.pinned x)).bits := by
  funext i
  simp only [RecordExpr.compile, Circuit.eval_comp, Circuit.eval_fanout, Circuit.eval_select,
    Function.comp_id, KESelectorCircuit.constants_eval, Circuit.eval_bundle]
  change ((e.bits i).compile (KESelectorCircuit.zero input) (KESelectorCircuit.one input)).eval
    (KESelectorCircuit.pinned x) 0 = _
  rw [Expr.compile_eval _ _ _ _ (KESelectorCircuit.pinned_zero x) (KESelectorCircuit.pinned_one x),
    RecordExpr.eval_bits]

theorem RecordExpr.compile_gates_le {input n k cap : Nat} (e : RecordExpr (input+2) n k cap)
    (seed : Fin input) (cost : Nat) (h : e.Bounded cost) :
    (e.compile seed).gates ≤ 3 + recordLength n k cap * cost := by
  simp only [RecordExpr.compile, Circuit.gates_comp, Circuit.gates_fanout, Circuit.gates_select,
    KESelectorCircuit.constants_gates, zero_add, Circuit.gates_bundle, Expr.compile_gates]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i : Fin (recordLength n k cap), cost :=
      Finset.sum_le_sum (fun i _ => e.bits_cost_le cost h i)
    _ = _ := by simp

end NuSeal.SourceProgramSerialization
