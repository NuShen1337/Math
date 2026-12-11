import Theoretical.Source.SourcePaddingCircuitOriginal
import MathlibImports

set_option backward.isDefEq.respectTransparency false

/-!
# Exact raw syntax of the original source and point compiler

This module exposes ordinary natural-number gate addresses.  The equalities
preserve the literal chronological NAND graph, including padding gates; they
are stronger than extensional circuit equivalence.  They are syntax lemmas,
not a claim that evaluating a Lean serializer has polynomial running time.
-/
namespace NuSeal.SourceProgramSerialization
open Compiler NandArithmetic UniversalNand

/-- Chronological, zero-based addresses of every original NAND gate. -/
def edges {n m : Nat} (p : NandProgram n m) : List (Nat × Nat) :=
  match p with
  | .inputs _ => []
  | .step prev left right => edges prev ++ [(left.val, right.val)]

@[simp] theorem edges_length {n m : Nat} (p : NandProgram n m) :
    (edges p).length = p.gates := by
  induction p with
  | inputs => rfl
  | step prev left right ih => simp [edges, NandProgram.gates, ih]

@[simp] theorem inputWire_val {n m : Nat} (p : NandProgram n m) (i : Fin n) :
    (p.inputWire i).val = i.val := by
  induction p with
  | inputs => rfl
  | step prev left right ih => exact ih

@[simp] theorem edges_compose {n m k : Nat}
    (p : NandProgram n m) (q : NandProgram m k) :
    edges (p.compose q) = edges p ++ edges q := by
  induction q with
  | inputs => simp [NandProgram.compose, edges]
  | step prev left right ih => simp [NandProgram.compose, edges, ih, List.append_assoc]

/-- Extend a map of input addresses by shifting the unchanged gate addresses. -/
def addressMap {n k : Nat} (f : Fin n → Fin k) (i : Nat) : Nat :=
  if hi : i < n then (f ⟨i, hi⟩).val else k + (i - n)

@[simp] theorem addressMap_input {n k : Nat} (f : Fin n → Fin k) (i : Fin n) :
    addressMap f i.val = (f i).val := by simp [addressMap, i.isLt]

@[simp] theorem rewire_wires {n m k : Nat} (p : NandProgram n m) (f : Fin n → Fin k) :
    (rewireProgram p f).wires = k + p.gates := by
  induction p with
  | inputs => rfl
  | step prev left right ih => simp [rewireProgram, NandProgram.gates, ih, Nat.add_assoc]

/-- Rewiring does not duplicate a gate and changes its index by a single offset. -/
theorem rewire_output_val {n m k : Nat} (p : NandProgram n m) (f : Fin n → Fin k)
    (i : Fin m) :
    ((rewireProgram p f).output i).val = addressMap f i.val := by
  induction p with
  | inputs => simp [rewireProgram, Circuit.select]
  | @step m prev left right ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [rewireProgram, NandConstruction.lastCasesDirect_last, Fin.val_last,
        rewire_wires]
      have hm := prev.wire_count
      simp only [addressMap]
      split_ifs <;> omega
    · simpa only [rewireProgram, NandConstruction.lastCasesDirect_castSucc,
        Fin.val_castSucc] using ih j

theorem edges_rewire {n m k : Nat} (p : NandProgram n m) (f : Fin n → Fin k) :
    edges (rewireProgram p f).program =
      (edges p).map (fun e => (addressMap f e.1, addressMap f e.2)) := by
  induction p with
  | inputs => rfl
  | step prev left right ih =>
    simp only [rewireProgram, edges, List.map_append, List.map_cons, List.map_nil,
      ih, rewire_output_val]

@[simp] theorem edges_relabel {n k r : Nat} (c : Circuit n k) (f : Fin n → Fin r) :
    edges (c.relabel f).program =
      (edges c.program).map (fun e => (addressMap f e.1, addressMap f e.2)) :=
  edges_rewire c.program f

@[simp] theorem relabel_output_val {n k r : Nat} (c : Circuit n k)
    (f : Fin n → Fin r) (i : Fin k) :
    ((c.relabel f).output i).val = addressMap f (c.output i).val :=
  rewire_output_val c.program f (c.output i)

theorem edges_comp {n k r : Nat} (p : Circuit n k) (q : Circuit k r) :
    edges (p.comp q).program = edges p.program ++
      (edges q.program).map (fun e => (addressMap p.output e.1, addressMap p.output e.2)) := by
  exact (edges_compose _ _).trans (congrArg (edges p.program ++ ·) (edges_relabel _ _))

theorem comp_output_val {n k r : Nat} (p : Circuit n k) (q : Circuit k r)
    (i : Fin r) : ((p.comp q).output i).val = addressMap p.output (q.output i).val :=
  relabel_output_val q p.output i

/-- Parallel composition changes only gate addresses in the right block. -/
theorem edges_fanout {n k r : Nat} (p : Circuit n k) (q : Circuit n r) :
    edges (p.fanout q).program = edges p.program ++
      (edges q.program).map (fun e =>
        (addressMap p.program.inputWire e.1, addressMap p.program.inputWire e.2)) := by
  exact (edges_compose _ _).trans (congrArg (edges p.program ++ ·) (edges_relabel _ _))

@[simp] theorem fanout_output_left_val {n k r : Nat} (p : Circuit n k)
    (q : Circuit n r) (i : Fin k) :
    ((p.fanout q).output (i.castAdd r)).val = (p.output i).val := by
  simp only [Circuit.fanout, Fin.append_left, inputWire_val]

@[simp] theorem fanout_output_right_val {n k r : Nat} (p : Circuit n k)
    (q : Circuit n r) (i : Fin r) :
    ((p.fanout q).output (i.natAdd k)).val =
      addressMap p.program.inputWire (q.output i).val := by
  simp only [Circuit.fanout, Fin.append_right, relabel_output_val]

/-- Raw typed-code addresses, with all proof transports erased. -/
def codeEdges {n t : Nat} (c : Code n t) : List (Nat × Nat) :=
  List.ofFn (fun j => ((c.gate j).1.val, (c.gate j).2.val))

@[simp] theorem codeEdges_ofProgram {n m : Nat} (p : NandProgram n m) (o : Fin m) :
    codeEdges (Code.ofProgram p o) = edges p := by
  induction p with
  | inputs => rfl
  | step prev left right ih =>
    unfold codeEdges
    rw [List.ofFn_succ']
    simp only [Code.ofProgram, Fin.lastCases_castSucc, Fin.lastCases_last, Fin.val_cast]
    rw [List.concat_eq_append]
    change codeEdges (Code.ofProgram prev left) ++ [(left.val, right.val)] = _
    rw [ih]
    rfl

@[simp] theorem codeEdges_append {n t : Nat} (c : Code n t) (l r : Fin (n+t)) :
    codeEdges (c.append l r) = codeEdges c ++ [(l.val, r.val)] := by
  unfold codeEdges
  rw [List.ofFn_succ']
  simp [Code.append]

@[simp] theorem pad_output_val {n t : Nat} (c : Code n t) (padding : Nat) :
    (c.pad padding).output.val = c.output.val := by
  induction padding with
  | zero => rfl
  | succ padding ih => exact ih

@[simp] theorem codeEdges_pad {n t : Nat} (c : Code n t) (padding : Nat) :
    codeEdges (c.pad padding) = codeEdges c ++
      List.replicate padding (c.output.val, c.output.val) := by
  induction padding with
  | zero => simp [Code.pad]
  | succ padding ih =>
    simp only [Code.pad, codeEdges_append, pad_output_val, ih,
      List.replicate_succ', List.append_assoc]

@[simp] theorem codeEdges_cast {n t u : Nat} (h : t = u) (c : Code n t) :
    codeEdges (SourceCircuitCompiler.castCode h c) = codeEdges c := by cases h; rfl

@[simp] theorem cast_output_val {n t u : Nat} (h : t = u) (c : Code n t) :
    (SourceCircuitCompiler.castCode h c).output.val = c.output.val := by cases h; rfl

/-- Exact list of gates of the actual endpoint code, including the existing
output-tied padding convention. -/
theorem source_code_edges {r d t : Nat} (B F : Nat)
    (p : SourceProgram (SourcePaddingCircuit.Instance r t) (SourceEncoding.bitLength r d B)) :
    codeEdges (SourcePaddingCircuit.code B F p) =
      edges (SourcePaddingCircuit.programCircuit B F p).program ++
        List.replicate (SourcePaddingCircuit.capacity r d t B -
          (SourcePaddingCircuit.programCircuit B F p).gates)
          (((SourcePaddingCircuit.programCircuit B F p).output 0).val,
           ((SourcePaddingCircuit.programCircuit B F p).output 0).val) := by
  simp [SourcePaddingCircuit.code]

theorem source_code_output {r d t : Nat} (B F : Nat)
    (p : SourceProgram (SourcePaddingCircuit.Instance r t) (SourceEncoding.bitLength r d B)) :
    (SourcePaddingCircuit.code B F p).output.val =
      ((SourcePaddingCircuit.programCircuit B F p).output 0).val := by
  simp [SourcePaddingCircuit.code]

/-- Read one raw edge endpoint, rejecting a missing gate index. -/
def rawEdgeSelect (es : List (Nat × Nat)) (right : Bool) (j wire : Nat) : Bool :=
  ((es[j]?).map (fun e => decide (wire = if right then e.2 else e.1))).getD false

@[simp] theorem rawEdgeSelect_code_left {n t : Nat} (c : Code n t)
    (j : Fin t) (i : Fin (wireCount n t)) :
    rawEdgeSelect (codeEdges c) false j.val i.val = c.serialize.left j i := by
  simp [rawEdgeSelect, codeEdges, j.isLt, Code.serialize, oneHot, Fin.ext_iff]

@[simp] theorem rawEdgeSelect_code_right {n t : Nat} (c : Code n t)
    (j : Fin t) (i : Fin (wireCount n t)) :
    rawEdgeSelect (codeEdges c) true j.val i.val = c.serialize.right j i := by
  simp [rawEdgeSelect, codeEdges, j.isLt, Code.serialize, oneHot, Fin.ext_iff]

@[simp] theorem serialize_output_val {n t : Nat} (c : Code n t)
    (i : Fin (wireCount n t)) :
    c.serialize.output i = decide (i.val = c.output.val) := by
  simp [Code.serialize, oneHot, Fin.ext_iff]

theorem rawEdgeSelect_pad (es : List (Nat × Nat)) (padding output : Nat)
    (right : Bool) (j wire : Nat) (hj : j < es.length + padding) :
    rawEdgeSelect (es ++ List.replicate padding (output, output)) right j wire =
      (rawEdgeSelect es right j wire || decide (es.length ≤ j ∧ wire = output)) := by
  by_cases h : j < es.length
  · have hn : ¬ es.length ≤ j := by omega
    simp only [rawEdgeSelect, List.getElem?_append_left h, hn, false_and,
      decide_false, Bool.or_false]
  · have hge : es.length ≤ j := by omega
    have hpad : j - es.length < padding := by omega
    have he : es[j]? = none := List.getElem?_eq_none (by omega)
    simp only [rawEdgeSelect, List.getElem?_append_right hge,
      List.getElem?_replicate_of_lt hpad, he, Option.map_none, Option.getD_none,
      Option.map_some, Option.getD_some, hge, true_and, Bool.false_or]
    cases right <;> rfl

end NuSeal.SourceProgramSerialization
