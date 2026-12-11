import Theoretical.Source.SourceProgramSerializationRaw
import Theoretical.Source.SourceProgramSerializationTopology
import Theoretical.Source.SourceProgramSerializationPointCircuit

/-!
# Literal gate-address generation for the original point compiler

The generator below reads only the descriptor bits and maintains a gate count
and output address. Its refinement identifies the original chronological edge
list, rather than merely an extensionally equivalent point predicate.
-/
set_option maxHeartbeats 2000000
namespace NuSeal.SourceProgramSerialization
open Compiler NandArithmetic SourceEncoding

@[simp] theorem circuit_wires {n k : Nat} (c : Circuit n k) :
    c.wires = n + c.gates := c.program.wire_count

@[simp] theorem edges_and : edges Circuit.and.program = [(0, 1), (2, 2)] := rfl

@[simp] theorem and_output_val : (Circuit.and.output 0).val = 3 := rfl

theorem edges_comp_and {n : Nat} (c : Circuit n 2) :
    edges (c.comp Circuit.and).program = edges c.program ++
      [((c.output 0).val, (c.output 1).val), (c.wires, c.wires)] := by
  rw [edges_comp, edges_and]
  simp [addressMap]

theorem comp_and_output_val {n : Nat} (c : Circuit n 2) :
    ((c.comp Circuit.and).output 0).val = c.wires + 1 := by
  rw [comp_output_val, and_output_val]
  simp [addressMap]

@[simp] theorem pointBit_edges {n : Nat} (p : BinaryWord n) (i : Fin n) :
    edges (SourcePaddingCircuit.pointBit p i).program =
      if bitToBool (p i) then [] else [(i.val, i.val)] := by
  by_cases hb : bitToBool (p i) = true
  · have hc : SourcePaddingCircuit.pointBit p i =
        Circuit.select (fun _ => i.castAdd 2) := by
      simp [SourcePaddingCircuit.pointBit, hb]
    rw [hc]
    simp only [hb, ↓reduceIte]
    rfl
  · have hc : SourcePaddingCircuit.pointBit p i =
        Circuit.not.relabel (fun _ => i.castAdd 2) := by
      simp [SourcePaddingCircuit.pointBit, hb]
    rw [hc]
    simp only [hb]
    rfl

@[simp] theorem pointBit_output_val {n : Nat} (p : BinaryWord n) (i : Fin n) :
    ((SourcePaddingCircuit.pointBit p i).output 0).val =
      if bitToBool (p i) then i.val else n + 2 := by
  by_cases hb : bitToBool (p i) = true
  · have hc : SourcePaddingCircuit.pointBit p i =
        Circuit.select (fun _ => i.castAdd 2) := by
      simp [SourcePaddingCircuit.pointBit, hb]
    rw [hc]
    simp only [hb, ↓reduceIte]
    rfl
  · have hc : SourcePaddingCircuit.pointBit p i =
        Circuit.not.relabel (fun _ => i.castAdd 2) := by
      simp [SourcePaddingCircuit.pointBit, hb]
    rw [hc]
    simp only [hb]
    rfl

theorem fanout_pointBit_edges {n : Nat} (c : Circuit (n + 2) 1)
    (p : BinaryWord n) (i : Fin n) :
    edges (c.fanout (SourcePaddingCircuit.pointBit p i)).program =
      edges c.program ++ (if bitToBool (p i) then [] else [(i.val, i.val)]) := by
  rw [edges_fanout, pointBit_edges]
  have hi : i.val < n + 2 := by omega
  cases h : bitToBool (p i) <;> simp [addressMap, hi]

theorem fanout_pointBit_output_left {n : Nat} (c : Circuit (n + 2) 1)
    (p : BinaryWord n) (i : Fin n) :
    ((c.fanout (SourcePaddingCircuit.pointBit p i)).output 0).val =
      (c.output 0).val := by
  exact fanout_output_left_val c (SourcePaddingCircuit.pointBit p i) 0

theorem fanout_pointBit_output_right {n : Nat} (c : Circuit (n + 2) 1)
    (p : BinaryWord n) (i : Fin n) :
    ((c.fanout (SourcePaddingCircuit.pointBit p i)).output 1).val =
      if bitToBool (p i) then i.val else n + 2 + c.gates := by
  rw [show (1 : Fin (1 + 1)) = (0 : Fin 1).natAdd 1 by rfl,
    fanout_output_right_val, pointBit_output_val]
  have hi : i.val < n + 2 := by omega
  cases h : bitToBool (p i) <;> simp [addressMap, hi]

/-- The raw compilation state contains only natural numbers and an edge list. -/
structure PointState where
  gateCount : Nat
  output : Nat
  edgeList : List (Nat × Nat)
  deriving DecidableEq

/-- Add the actual optional literal inverter and the actual two-gate AND. -/
def PointState.append (n : Nat) (s : PointState) (i : Nat) (b : Bool) : PointState :=
  let z := if b then 0 else 1
  let literal := if b then i else n + 2 + s.gateCount
  let conjunction := n + 2 + s.gateCount + z
  { gateCount := s.gateCount + z + 2
    output := conjunction + 1
    edgeList := s.edgeList ++ (if b then [] else [(i, i)]) ++
      [(s.output, literal), (conjunction, conjunction)] }

/-- Recursive generator for any sequence of positions of one point descriptor. -/
def pointState {n : Nat} (p : BinaryWord n) :
    {k : Nat} → (Fin k → Fin n) → PointState
  | 0, _ => ⟨0, n + 1, []⟩
  | k + 1, f =>
      (pointState p (fun i => f i.castSucc)).append n
        (f (Fin.last k)).val (bitToBool (p (f (Fin.last k))))

/-- Exact chronological syntax and output of every partial point conjunction. -/
theorem pointState_refines {n k : Nat} (p : BinaryWord n) (f : Fin k → Fin n) :
    let c := Circuit.all (SourcePaddingCircuit.one n)
      (fun i => SourcePaddingCircuit.pointBit p (f i))
    (pointState p f).gateCount = c.gates ∧
      (pointState p f).output = (c.output 0).val ∧
      (pointState p f).edgeList = edges c.program := by
  induction k with
  | zero => simp [pointState, Circuit.all, Circuit.select, SourcePaddingCircuit.one, edges,
      Circuit.gates, NandProgram.gates]
  | succ k ih =>
    have hp := ih (fun i => f i.castSucc)
    dsimp only at hp ⊢
    rcases hp with ⟨hg, ho, he⟩
    simp only [pointState, PointState.append, Circuit.all, Circuit.gates_comp,
      Circuit.gates_fanout, SourceProgramSerializationTopology.pointBit_gates_exact,
      Circuit.gates_and, edges_comp_and, comp_and_output_val,
      fanout_pointBit_edges, fanout_pointBit_output_left, fanout_pointBit_output_right,
      circuit_wires, hg, ho, he]
    simp [Nat.add_assoc]

open scoped BigOperators

/-- Number of false literals in the specified sequence of descriptor positions. -/
def pointZeroCount {n k : Nat} (p : BinaryWord n) (f : Fin k → Fin n) : Nat :=
  ∑ i, if bitToBool (p (f i)) then 0 else 1

theorem pointState_gateCount {n k : Nat} (p : BinaryWord n) (f : Fin k → Fin n) :
    (pointState p f).gateCount = 2 * k + pointZeroCount p f := by
  induction k with
  | zero => simp [pointState, pointZeroCount]
  | succ k ih =>
    simp only [pointState, PointState.append, ih, pointZeroCount, Fin.sum_univ_castSucc]
    omega

/-- Empty conjunctions select the one pin; every nonempty one ends at its last NAND. -/
theorem pointState_output {n k : Nat} (p : BinaryWord n) (f : Fin k → Fin n) :
    (pointState p f).output =
      if k = 0 then n + 1 else n + 2 + (pointState p f).gateCount - 1 := by
  cases k with
  | zero => simp [pointState]
  | succ k =>
    simp only [pointState, PointState.append, Nat.add_eq_zero_iff, Nat.one_ne_zero,
      and_false, ↓reduceIte]
    omega

@[simp] theorem pointState_edgeList_length {n k : Nat}
    (p : BinaryWord n) (f : Fin k → Fin n) :
    (pointState p f).edgeList.length = (pointState p f).gateCount := by
  have h := pointState_refines p f
  rw [h.2.2, edges_length, h.1]
  rfl

/-- Exact syntax, not a truth-table replacement, of the original unrestricted point. -/
theorem pointCircuit_edges {n : Nat} (p : BinaryWord n) :
    edges (SourcePaddingCircuit.pointCircuit p).program = (pointState p id).edgeList := by
  exact (pointState_refines p id).2.2.symm

theorem pointCircuit_output {n : Nat} (p : BinaryWord n) :
    ((SourcePaddingCircuit.pointCircuit p).output 0).val =
      if n = 0 then n + 1 else n + 2 + 2 * n + pointZeroCount p id - 1 := by
  change ((Circuit.all (SourcePaddingCircuit.one n)
    (fun i => SourcePaddingCircuit.pointBit p (id i))).output 0).val = _
  rw [← (pointState_refines p id).2.1, pointState_output, pointState_gateCount]
  congr 1
  omega

/-- Raw point-state entry point on ordinary Boolean descriptor bits. -/
def pointDescriptorState {n : Nat} (x : Fin n → Bool) : PointState :=
  pointState (fun i => boolToBit (x i)) id

theorem pointDescriptorState_edges {n : Nat} (x : Fin n → Bool) :
    (pointDescriptorState x).edgeList =
      edges (SourcePaddingCircuit.pointCircuit (fun i => boolToBit (x i))).program := by
  exact (pointCircuit_edges _).symm

theorem pointDescriptorState_gateCount {n : Nat} (x : Fin n → Bool) :
    (pointDescriptorState x).gateCount = 2 * n + ∑ i, if x i then 0 else 1 := by
  simp [pointDescriptorState, pointState_gateCount, pointZeroCount]

theorem pointDescriptorState_output {n : Nat} (x : Fin n → Bool) :
    (pointDescriptorState x).output = if n = 0 then n + 1 else
      n + 2 + 2 * n + (∑ i, if x i then 0 else 1) - 1 := by
  simp only [pointDescriptorState, pointState_output, pointState_gateCount,
    pointZeroCount, id_eq, bitToBool_boolToBit]
  congr 1
  omega

/-- An actual initial segment of the original point descriptor. -/
def pointPrefixState {n : Nat} (p : BinaryWord n) (q : Nat) (hq : q ≤ n) : PointState :=
  pointState p (Fin.castLE hq)

/-- Restricting to a prefix changes neither the original input arity nor its pins. -/
theorem pointPrefixState_succ {n : Nat} (p : BinaryWord n)
    (q : Nat) (hq : q + 1 ≤ n) :
    pointPrefixState p (q + 1) hq =
      (pointPrefixState p q (by omega)).append n q
        (bitToBool (p ⟨q, by omega⟩)) := by
  unfold pointPrefixState
  simp only [pointState, Fin.val_castLE, Fin.val_last]
  congr 2

/-- Prefix zero counts are sufficient for the next literal block's starting gate. -/
theorem pointPrefixState_gateCount {n : Nat} (p : BinaryWord n)
    (q : Nat) (hq : q ≤ n) :
    (pointPrefixState p q hq).gateCount =
      2 * q + ∑ i : Fin q, if bitToBool (p (Fin.castLE hq i)) then 0 else 1 := by
  exact pointState_gateCount p (Fin.castLE hq)

theorem pointPrefixState_output {n : Nat} (p : BinaryWord n)
    (q : Nat) (hq : q ≤ n) :
    (pointPrefixState p q hq).output =
      if q = 0 then n + 1 else n + 2 + (pointPrefixState p q hq).gateCount - 1 := by
  exact pointState_output p (Fin.castLE hq)

@[simp] theorem rawEdgeSelect_nil (right : Bool) (j wire : Nat) :
    rawEdgeSelect [] right j wire = false := rfl

theorem rawEdgeSelect_outside (es : List (Nat × Nat)) (right : Bool) (j wire : Nat)
    (hj : es.length ≤ j) : rawEdgeSelect es right j wire = false := by
  simp [rawEdgeSelect, List.getElem?_eq_none hj]

theorem rawEdgeSelect_append (es fs : List (Nat × Nat)) (right : Bool) (j wire : Nat) :
    rawEdgeSelect (es ++ fs) right j wire =
      if j < es.length then rawEdgeSelect es right j wire
      else rawEdgeSelect fs right (j - es.length) wire := by
  by_cases hj : j < es.length <;> simp [rawEdgeSelect, List.getElem?_append, hj]

theorem pointBlockSelect_before (n i zeros : Nat) (b right : Bool) (j wire : Nat)
    (hj : j < 2 * i + zeros) : pointBlockSelect n i zeros b right j wire = false := by
  cases b <;> cases right <;> simp [pointBlockSelect] <;> omega

/-- Appending one literal's exact edges is exactly disjoining its compact selector. -/
theorem rawEdgeSelect_append_pointState (n i zeros : Nat) (s : PointState)
    (b right : Bool) (j wire : Nat)
    (hg : s.gateCount = 2 * i + zeros) (hl : s.edgeList.length = s.gateCount)
    (ho : s.output = if i = 0 then n + 1 else n + 2 + s.gateCount - 1) :
    rawEdgeSelect (s.append n i b).edgeList right j wire =
      (rawEdgeSelect s.edgeList right j wire || pointBlockSelect n i zeros b right j wire) := by
  change rawEdgeSelect (s.edgeList ++ (if b then [] else [(i, i)]) ++
    [(s.output, if b then i else n + 2 + s.gateCount),
      (n + 2 + s.gateCount + (if b then 0 else 1),
       n + 2 + s.gateCount + (if b then 0 else 1))]) right j wire = _
  rw [List.append_assoc, rawEdgeSelect_append]
  by_cases hj : j < s.edgeList.length
  · rw [ite_eq_left hj, pointBlockSelect_before n i zeros b right j wire (by omega)]
    simp
  · rw [ite_eq_right hj, rawEdgeSelect_outside s.edgeList right j wire (by omega)]
    simp only [Bool.false_or]
    apply Bool.eq_iff_iff.mpr
    cases b <;> cases right <;>
      simp [rawEdgeSelect, List.getElem?_cons, pointBlockSelect, hl, hg, ho] <;>
      split_ifs <;> simp_all <;> omega

/-- The recursive prefix count is exactly the counter used by the gate generator. -/
theorem pointPrefixState_gateCount_falseBefore {n : Nat} (x : Fin n → Bool)
    (q : Nat) (hq : q ≤ n) :
    (pointPrefixState (fun i => boolToBit (x i)) q hq).gateCount =
      2 * q + falseBefore x q := by
  induction q with
  | zero => simp [pointPrefixState, pointState]
  | succ q ih =>
    rw [pointPrefixState_succ]
    simp only [PointState.append, bitToBool_boolToBit, ih (by omega)]
    have hh := falseBefore_succ x (⟨q, by omega⟩ : Fin n)
    dsimp only at hh
    omega

/-- Every selected prefix edge comes from exactly one of its literal blocks. -/
theorem pointPrefixState_select_iff {n : Nat} (x : Fin n → Bool)
    (q : Nat) (hq : q ≤ n) (right : Bool) (j wire : Nat) :
    rawEdgeSelect (pointPrefixState (fun i => boolToBit (x i)) q hq).edgeList
      right j wire = true ↔
      ∃ i : Fin n, i.val < q ∧
        pointBlockSelect n i.val (falseBefore x i.val) (x i) right j wire = true := by
  induction q with
  | zero => simp [pointPrefixState, pointState]
  | succ q ih =>
    rw [pointPrefixState_succ]
    simp only [bitToBool_boolToBit]
    rw [rawEdgeSelect_append_pointState n q (falseBefore x q) _ _ right j wire
      (pointPrefixState_gateCount_falseBefore x q (by omega))
      (pointState_edgeList_length _ _) (pointPrefixState_output _ q (by omega))]
    rw [Bool.or_eq_true, ih (by omega)]
    constructor
    · rintro (⟨i, hi, hb⟩ | hb)
      · exact ⟨i, by omega, hb⟩
      · exact ⟨⟨q, Nat.lt_of_lt_of_le (Nat.lt_succ_self q) hq⟩, Nat.lt_succ_self q, hb⟩
    · rintro ⟨i, hi, hb⟩
      by_cases hi' : i.val < q
      · exact Or.inl ⟨i, hi', hb⟩
      · have he : i = (⟨q, Nat.lt_of_lt_of_le (Nat.lt_succ_self q) hq⟩ : Fin n) :=
          Fin.ext (show i.val = q by omega)
        exact Or.inr (by simpa only [he] using hb)

/-- Literal equality between the descriptor-driven generator and original gate edges. -/
theorem pointDescriptorState_select {n : Nat} (x : Fin n → Bool)
    (right : Bool) (j wire : Nat) :
    rawEdgeSelect (pointDescriptorState x).edgeList right j wire =
      pointActiveSelector x right j wire := by
  apply Bool.eq_iff_iff.mpr
  change rawEdgeSelect
    (pointPrefixState (fun i => boolToBit (x i)) n (le_refl n)).edgeList right j wire = true ↔ _
  rw [pointPrefixState_select_iff]
  simp [pointActiveSelector, List.any_eq_true]

/-- The raw active-edge selector is exactly that of the existing point circuit. -/
theorem pointCircuit_activeSelector {n : Nat} (x : Fin n → Bool)
    (right : Bool) (j wire : Nat) :
    rawEdgeSelect (edges (SourcePaddingCircuit.pointCircuit
      (fun i => boolToBit (x i))).program) right j wire =
        pointActiveSelector x right j wire := by
  rw [← pointDescriptorState_edges]
  exact pointDescriptorState_select x right j wire

/-- The compact generator's output coordinate is the original output address. -/
theorem pointCircuit_outputAddress {n : Nat} (x : Fin n → Bool) :
    ((SourcePaddingCircuit.pointCircuit (fun i => boolToBit (x i))).output 0).val =
      pointOutputAddress n (falseBefore x n) := by
  rw [pointCircuit_output, falseBefore_all]
  simp only [pointZeroCount, id_eq, bitToBool_boolToBit, pointOutputAddress]
  congr 1
  omega

/-- The active count used for padding is also the original gate count. -/
theorem pointCircuit_gateCount_falseBefore {n : Nat} (x : Fin n → Bool) :
    (SourcePaddingCircuit.pointCircuit (fun i => boolToBit (x i))).gates =
      2 * n + falseBefore x n := by
  change (Circuit.all (SourcePaddingCircuit.one n)
    (fun i => SourcePaddingCircuit.pointBit (fun i => boolToBit (x i)) (id i))).gates = _
  rw [← (pointState_refines (fun i => boolToBit (x i)) id).1]
  rw [pointState_gateCount, falseBefore_all]
  simp only [pointZeroCount, id_eq, bitToBool_boolToBit]

end NuSeal.SourceProgramSerialization
