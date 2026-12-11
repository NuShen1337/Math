import Theoretical.Source.SourceProgramSerializationPointRaw
import Theoretical.Circuits.UniversalNandExpr

/-!
# Finite one-hot records for exact, variable-length NAND syntax

A record stores the actual gate count, the compact gate addresses, and every
output address. Unused gate rows are zero. This is an intermediate bit-array
representation for exact compositional serialization, not a new iO endpoint.
-/
namespace NuSeal.SourceProgramSerialization
open Compiler NandArithmetic UniversalNand

/-- Public storage capacity is separate from the dynamically selected gate count. -/
structure SyntaxRecord (n k cap : Nat) where
  size : Fin (cap+1) → Bool
  edge : Bool → Fin cap → Fin (n+cap) → Bool
  output : Fin k → Fin (n+cap) → Bool

/-- Total reads reject indices outside the public finite arrays. -/
def SyntaxRecord.readSize {n k cap : Nat} (s : SyntaxRecord n k cap) (j : Nat) : Bool :=
  if h : j < cap+1 then s.size ⟨j,h⟩ else false

def SyntaxRecord.readEdge {n k cap : Nat} (s : SyntaxRecord n k cap)
    (side : Bool) (j wire : Nat) : Bool :=
  if hj : j < cap then if hw : wire < n+cap then s.edge side ⟨j,hj⟩ ⟨wire,hw⟩ else false
  else false

def SyntaxRecord.readOutput {n k cap : Nat} (s : SyntaxRecord n k cap)
    (o : Fin k) (wire : Nat) : Bool :=
  if h : wire < n+cap then s.output o ⟨wire,h⟩ else false

/-- Exact raw representation of a genuine circuit at a public cap. -/
def encodeCircuit {n k : Nat} (c : Circuit n k) (cap : Nat) : SyntaxRecord n k cap where
  size i := decide (i.val = c.gates)
  edge side j wire := rawEdgeSelect (edges c.program) side j.val wire.val
  output o wire := decide (wire.val = (c.output o).val)

/-- All recorded edge addresses are genuine earlier circuit wires. -/
theorem edges_addresses_lt {n m : Nat} (p : NandProgram n m) (e : Nat × Nat)
    (he : e ∈ edges p) : e.1 < m ∧ e.2 < m := by
  induction p with
  | inputs => simp [edges] at he
  | @step m prev left right ih =>
    simp only [edges, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · have hh := ih he
      omega
    · exact ⟨Nat.lt_succ_of_lt left.isLt, Nat.lt_succ_of_lt right.isLt⟩

theorem rawEdgeSelect_true_iff (es : List (Nat × Nat)) (side : Bool) (j wire : Nat) :
    rawEdgeSelect es side j wire = true ↔
      ∃ e, es[j]? = some e ∧ wire = (if side then e.2 else e.1) := by
  unfold rawEdgeSelect
  cases h : es[j]? <;> simp []

theorem rawEdgeSelect_wire_lt {n m : Nat} (p : NandProgram n m)
    (side : Bool) (j wire : Nat) (h : rawEdgeSelect (edges p) side j wire = true) : wire < m := by
  rcases (rawEdgeSelect_true_iff _ _ _ _).mp h with ⟨e, he, rfl⟩
  have hm := edges_addresses_lt p e (List.mem_of_getElem? he)
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem rawEdgeSelect_gate_lt (es : List (Nat × Nat)) (side : Bool) (j wire : Nat)
    (h : rawEdgeSelect es side j wire = true) : j < es.length := by
  rcases (rawEdgeSelect_true_iff _ _ _ _).mp h with ⟨e, he, _⟩
  exact List.getElem?_eq_some_iff.mp he |>.choose

@[simp] theorem encodeCircuit_readSize {n k : Nat} (c : Circuit n k) (cap : Nat)
    (hc : c.gates ≤ cap) (j : Nat) :
    (encodeCircuit c cap).readSize j = decide (j = c.gates) := by
  unfold SyntaxRecord.readSize encodeCircuit
  split_ifs with h
  · rfl
  · have hj : j ≠ c.gates := by omega
    simp [hj]

@[simp] theorem encodeCircuit_readOutput {n k : Nat} (c : Circuit n k) (cap : Nat)
    (hc : c.gates ≤ cap) (o : Fin k) (wire : Nat) :
    (encodeCircuit c cap).readOutput o wire = decide (wire = (c.output o).val) := by
  unfold SyntaxRecord.readOutput encodeCircuit
  split_ifs with h
  · rfl
  · have ho := (c.output o).isLt
    have hw := c.program.wire_count
    have he : wire ≠ (c.output o).val := by unfold Circuit.gates at hc; omega
    simp [he]

@[simp] theorem encodeCircuit_readEdge {n k : Nat} (c : Circuit n k) (cap : Nat)
    (hc : c.gates ≤ cap) (side : Bool) (j wire : Nat) :
    (encodeCircuit c cap).readEdge side j wire = rawEdgeSelect (edges c.program) side j wire := by
  unfold SyntaxRecord.readEdge encodeCircuit
  split_ifs with hj hw
  · rfl
  · symm
    apply Bool.eq_false_iff.mpr
    intro h
    have hh := rawEdgeSelect_wire_lt c.program side j wire h
    have hcount := c.program.wire_count
    unfold Circuit.gates at hc
    omega
  · symm
    apply Bool.eq_false_iff.mpr
    intro h
    have hh := rawEdgeSelect_gate_lt _ side j wire h
    rw [edges_length] at hh
    unfold Circuit.gates at hc
    omega

/-- Polynomial one-hot multiplexer on a public natural-number range. -/
def rangeAny (bound : Nat) (p : Nat → Bool) : Bool :=
  (List.range bound).any p

@[simp] theorem rangeAny_true_iff (bound : Nat) (p : Nat → Bool) :
    rangeAny bound p = true ↔ ∃ i, i < bound ∧ p i = true := by
  simp [rangeAny, List.any_eq_true]

/-- One-hot size selectors remove a bounded enumeration exactly. -/
theorem rangeAny_onehot (bound value : Nat) (hv : value < bound) (p : Nat → Bool) :
    rangeAny bound (fun i => decide (i = value) && p i) = p value := by
  apply Bool.eq_iff_iff.mpr
  simp [rangeAny_true_iff, hv]

/-- Exact map of one endpoint through a public wire-relabel function. -/
theorem rawEdgeSelect_map (es : List (Nat × Nat)) (bound : Nat) (f : Nat → Nat)
    (hbound : ∀ e ∈ es, e.1 < bound ∧ e.2 < bound)
    (side : Bool) (j wire : Nat) :
    rawEdgeSelect (es.map (fun e => (f e.1, f e.2))) side j wire =
      rangeAny bound (fun v => rawEdgeSelect es side j v && decide (wire = f v)) := by
  apply Bool.eq_iff_iff.mpr
  rw [rawEdgeSelect_true_iff, rangeAny_true_iff]
  simp only [List.getElem?_map, Bool.and_eq_true, decide_eq_true_eq]
  cases he : es[j]? with
  | none => simp [he, rawEdgeSelect]
  | some e =>
    have h := hbound e (List.mem_of_getElem? he)
    cases side <;> simp [he, rawEdgeSelect] <;> omega

/-- First-gate count convolution, over only polynomially many possible counts. -/
def recordSizeComp {n k r a b : Nat} (p : SyntaxRecord n k a)
    (q : SyntaxRecord k r b) (s : Nat) : Bool :=
  rangeAny (a+1) (fun gp => p.readSize gp &&
    rangeAny (b+1) (fun gq => q.readSize gq && decide (s = gp+gq)))

/-- Remap the second circuit's input wires through the first circuit's outputs;
its internal gate slots are shifted by the first circuit's dynamic size. -/
def recordCompWire {n k a : Nat} (p : SyntaxRecord n k a)
    (gp v wire : Nat) : Bool :=
  if hv : v < k then p.readOutput ⟨v,hv⟩ wire
  else decide (wire = n+gp+(v-k))

def recordCompEdge {n k r a b : Nat} (p : SyntaxRecord n k a)
    (q : SyntaxRecord k r b) (side : Bool) (j wire : Nat) : Bool :=
  p.readEdge side j wire ||
    rangeAny (a+1) (fun gp => p.readSize gp &&
      rangeAny b (fun qj => decide (j = gp+qj) &&
        rangeAny (k+b) (fun v => q.readEdge side qj v && recordCompWire p gp v wire)))

def recordCompOutput {n k r a b : Nat} (p : SyntaxRecord n k a)
    (q : SyntaxRecord k r b) (o : Fin r) (wire : Nat) : Bool :=
  rangeAny (a+1) (fun gp => p.readSize gp &&
    rangeAny (k+b) (fun v => q.readOutput o v && recordCompWire p gp v wire))

def composeRecord {n k r a b : Nat} (p : SyntaxRecord n k a)
    (q : SyntaxRecord k r b) : SyntaxRecord n r (a+b) where
  size s := recordSizeComp p q s.val
  edge side j wire := recordCompEdge p q side j.val wire.val
  output o wire := recordCompOutput p q o wire.val

/-- Dynamic wire replacement agrees with literal Circuit.comp relabeling. -/
theorem recordCompWire_encode {n k : Nat} (p : Circuit n k) (a : Nat)
    (ha : p.gates ≤ a) (v wire : Nat) :
    recordCompWire (encodeCircuit p a) p.gates v wire =
      decide (wire = addressMap p.output v) := by
  unfold recordCompWire addressMap
  split_ifs with hv
  · exact encodeCircuit_readOutput p a ha ⟨v,hv⟩ wire
  · rw [p.program.wire_count]
    rfl

theorem recordSizeComp_encode {n k r : Nat} (p : Circuit n k) (q : Circuit k r)
    (a b : Nat) (ha : p.gates ≤ a) (hb : q.gates ≤ b) (s : Nat) :
    recordSizeComp (encodeCircuit p a) (encodeCircuit q b) s = decide (s = (p.comp q).gates) := by
  simp only [recordSizeComp, encodeCircuit_readSize _ _ ha, encodeCircuit_readSize _ _ hb]
  rw [rangeAny_onehot _ _ (by omega), rangeAny_onehot _ _ (by omega), Circuit.gates_comp]

theorem recordCompOutput_encode {n k r : Nat} (p : Circuit n k) (q : Circuit k r)
    (a b : Nat) (ha : p.gates ≤ a) (hb : q.gates ≤ b) (o : Fin r) (wire : Nat) :
    recordCompOutput (encodeCircuit p a) (encodeCircuit q b) o wire =
      decide (wire = ((p.comp q).output o).val) := by
  simp only [recordCompOutput, encodeCircuit_readSize _ _ ha,
    encodeCircuit_readOutput _ _ hb]
  rw [rangeAny_onehot _ _ (by omega)]
  have hq : (q.output o).val < k+b := by
    have h := (q.output o).isLt
    have he := q.program.wire_count
    unfold Circuit.gates at hb
    omega
  rw [rangeAny_onehot _ _ hq, recordCompWire_encode _ _ ha, comp_output_val]

/-- A bounded placement scan does not introduce an index-decoding oracle. -/
theorem rangeAny_placed (bound offset j : Nat) (p : Nat → Bool)
    (hp : ∀ i, bound ≤ i → p i = false) :
    rangeAny bound (fun i => decide (j = offset+i) && p i) =
      if offset ≤ j then p (j-offset) else false := by
  apply Bool.eq_iff_iff.mpr
  rw [rangeAny_true_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases hj : offset ≤ j
  · rw [ite_eq_left hj]
    constructor
    · rintro ⟨i, hi, he, hpi⟩
      have he' : i = j-offset := by omega
      simpa [he'] using hpi
    · intro hpi
      have hi : j-offset < bound := by
        by_contra hn
        have hf := hp (j-offset) (by omega)
        rw [hf] at hpi
        contradiction
      exact ⟨j-offset, hi, by omega, hpi⟩
  · rw [ite_eq_right hj]
    constructor
    · rintro ⟨i, _, he, _⟩
      omega
    · intro h
      contradiction

theorem rawEdgeSelect_append_or (es fs : List (Nat × Nat)) (side : Bool) (j wire : Nat) :
    rawEdgeSelect (es ++ fs) side j wire =
      (rawEdgeSelect es side j wire ||
        if es.length ≤ j then rawEdgeSelect fs side (j-es.length) wire else false) := by
  rw [rawEdgeSelect_append]
  by_cases hj : j < es.length
  · simp [hj, Nat.not_le.mpr hj]
  · simp [hj, Nat.le_of_not_gt hj, rawEdgeSelect_outside es side j wire (by omega)]

/-- Exact active-gate assembly under sequential composition. -/
theorem recordCompEdge_encode {n k r : Nat} (p : Circuit n k) (q : Circuit k r)
    (a b : Nat) (ha : p.gates ≤ a) (hb : q.gates ≤ b)
    (side : Bool) (j wire : Nat) :
    recordCompEdge (encodeCircuit p a) (encodeCircuit q b) side j wire =
      rawEdgeSelect (edges (p.comp q).program) side j wire := by
  simp only [recordCompEdge, encodeCircuit_readEdge _ _ ha, encodeCircuit_readEdge _ _ hb,
    encodeCircuit_readSize _ _ ha]
  rw [rangeAny_onehot _ _ (by omega)]
  simp only [recordCompWire_encode _ _ ha]
  have hbound : ∀ e ∈ edges q.program, e.1 < k+b ∧ e.2 < k+b := by
    intro e he
    have h := edges_addresses_lt q.program e he
    have hw := q.program.wire_count
    unfold Circuit.gates at hb
    omega
  simp_rw [← rawEdgeSelect_map _ _ _ hbound]
  rw [rangeAny_placed]
  · rw [edges_comp, rawEdgeSelect_append_or, edges_length]
    rfl
  · intro i hi
    apply rawEdgeSelect_outside
    simp only [List.length_map, edges_length]
    exact hb.trans hi

theorem SyntaxRecord.ext {n k cap : Nat} {a b : SyntaxRecord n k cap}
    (hs : a.size = b.size) (he : a.edge = b.edge) (ho : a.output = b.output) : a = b := by
  cases a
  cases b
  simp_all

/-- Literal composition is computed solely from the two finite bit records. -/
theorem composeRecord_encode {n k r : Nat} (p : Circuit n k) (q : Circuit k r)
    (a b : Nat) (ha : p.gates ≤ a) (hb : q.gates ≤ b) :
    composeRecord (encodeCircuit p a) (encodeCircuit q b) = encodeCircuit (p.comp q) (a+b) := by
  apply SyntaxRecord.ext
  · funext s
    exact recordSizeComp_encode p q a b ha hb s.val
  · funext side j wire
    exact recordCompEdge_encode p q a b ha hb side j.val wire.val
  · funext o wire
    exact recordCompOutput_encode p q a b ha hb o wire.val

/-- Extend finite record storage without inserting actual NAND gates. -/
def resizeRecord {n k a : Nat} (p : SyntaxRecord n k a) (cap : Nat) : SyntaxRecord n k cap where
  size s := p.readSize s.val
  edge side j wire := p.readEdge side j.val wire.val
  output o wire := p.readOutput o wire.val

theorem resizeRecord_encode {n k : Nat} (c : Circuit n k) (a cap : Nat) (ha : c.gates ≤ a) :
    resizeRecord (encodeCircuit c a) cap = encodeCircuit c cap := by
  apply SyntaxRecord.ext
  · funext s
    exact encodeCircuit_readSize c a ha s.val
  · funext side j wire
    exact encodeCircuit_readEdge c a ha side j.val wire.val
  · funext o wire
    exact encodeCircuit_readOutput c a ha o wire.val

/-- A branch selects complete finite arrays; both alternatives remain ordinary data. -/
def chooseRecord {n k a b : Nat} (bit : Bool) (yes : SyntaxRecord n k a)
    (no : SyntaxRecord n k b) : SyntaxRecord n k (a+b) :=
  if bit then resizeRecord yes (a+b) else resizeRecord no (a+b)

theorem chooseRecord_encode {n k : Nat} (bit : Bool) (yes no : Circuit n k)
    (a b : Nat) (ha : yes.gates ≤ a) (hb : no.gates ≤ b) :
    chooseRecord bit (encodeCircuit yes a) (encodeCircuit no b) =
      encodeCircuit (if bit then yes else no) (a+b) := by
  cases bit <;> simp [chooseRecord, resizeRecord_encode, ha, hb]

/-- A record's original raw input coordinates require no dynamic computation. -/
def keepInputsRecord {n k cap : Nat} (p : SyntaxRecord n k cap) : SyntaxRecord n n cap where
  size := p.size
  edge := p.edge
  output i wire := decide (wire.val = i.val)

def keepInputsCircuit {n k : Nat} (p : Circuit n k) : Circuit n n :=
  ⟨p.wires, p.program, p.program.inputWire⟩

theorem keepInputsRecord_encode {n k : Nat} (p : Circuit n k) (cap : Nat) :
    keepInputsRecord (encodeCircuit p cap) = encodeCircuit (keepInputsCircuit p) cap := by
  apply SyntaxRecord.ext
  · rfl
  · rfl
  · funext i wire
    simp [keepInputsRecord, encodeCircuit, keepInputsCircuit, inputWire_val]

/-- Parallel assembly is sequential assembly retaining the old input addresses. -/
def fanoutRecord {n k r a b : Nat} (p : SyntaxRecord n k a) (q : SyntaxRecord n r b) :
    SyntaxRecord n (k+r) (a+b) where
  size := (composeRecord (keepInputsRecord p) q).size
  edge := (composeRecord (keepInputsRecord p) q).edge
  output := Fin.append (fun i wire => p.readOutput i wire.val)
    (composeRecord (keepInputsRecord p) q).output

theorem fanoutRecord_encode {n k r : Nat} (p : Circuit n k) (q : Circuit n r)
    (a b : Nat) (ha : p.gates ≤ a) (hb : q.gates ≤ b) :
    fanoutRecord (encodeCircuit p a) (encodeCircuit q b) = encodeCircuit (p.fanout q) (a+b) := by
  have hk : (keepInputsCircuit p).gates ≤ a := ha
  have he := composeRecord_encode (keepInputsCircuit p) q a b hk hb
  rw [← keepInputsRecord_encode] at he
  apply SyntaxRecord.ext
  · funext s
    change (composeRecord (keepInputsRecord (encodeCircuit p a)) (encodeCircuit q b)).size s = _
    rw [he]
    simp only [encodeCircuit, Circuit.gates_comp, Circuit.gates_fanout]
    rfl
  · funext side j wire
    change (composeRecord (keepInputsRecord (encodeCircuit p a)) (encodeCircuit q b)).edge side j wire = _
    rw [he]
    change rawEdgeSelect (edges ((keepInputsCircuit p).comp q).program) side j.val wire.val =
      rawEdgeSelect (edges (p.fanout q).program) side j.val wire.val
    rw [edges_comp, edges_fanout]
    rfl
  · funext i wire
    refine Fin.addCases (fun o => ?_) (fun o => ?_) i
    · simp only [fanoutRecord, Fin.append_left]
      rw [encodeCircuit_readOutput p a ha]
      change decide (wire.val = (p.output o).val) =
        decide (wire.val = ((p.fanout q).output (o.castAdd r)).val)
      rw [fanout_output_left_val]
    · simp only [fanoutRecord, Fin.append_right]
      rw [he]
      simp only [encodeCircuit, comp_output_val, fanout_output_right_val]
      rfl

/-- Fixed output rewiring needs no array arithmetic or gates. -/
def mapOutputRecord {n k cap r : Nat} (p : SyntaxRecord n k cap) (f : Fin r → Fin k) :
    SyntaxRecord n r cap where
  size := p.size
  edge := p.edge
  output := p.output ∘ f

theorem mapOutputRecord_encode {n k r : Nat} (p : Circuit n k) (cap : Nat) (f : Fin r → Fin k) :
    mapOutputRecord (encodeCircuit p cap) f = encodeCircuit (p.mapOutput f) cap := rfl

def relabelRecord {n k cap r : Nat} (p : SyntaxRecord n k cap) (f : Fin n → Fin r) :
    SyntaxRecord r k cap where
  size := p.size
  edge side j wire := rangeAny (n+cap) (fun v =>
    p.readEdge side j.val v && decide (wire.val = addressMap f v))
  output o wire := rangeAny (n+cap) (fun v =>
    p.readOutput o v && decide (wire.val = addressMap f v))

theorem relabelRecord_encode {n k r : Nat} (p : Circuit n k) (cap : Nat)
    (hp : p.gates ≤ cap) (f : Fin n → Fin r) :
    relabelRecord (encodeCircuit p cap) f = encodeCircuit (p.relabel f) cap := by
  apply SyntaxRecord.ext
  · funext s
    simp only [relabelRecord, encodeCircuit, Circuit.gates_relabel]
  · funext side j wire
    change (rangeAny (n+cap) (fun v => (encodeCircuit p cap).readEdge side j.val v &&
      decide (wire.val = addressMap f v))) =
      rawEdgeSelect (edges (p.relabel f).program) side j.val wire.val
    simp only [encodeCircuit_readEdge _ _ hp]
    rw [edges_relabel]
    apply (rawEdgeSelect_map _ _ _ _ _ _ _).symm
    intro e he
    have h := edges_addresses_lt p.program e he
    have hw := p.program.wire_count
    unfold Circuit.gates at hp
    omega
  · funext o wire
    change (rangeAny (n+cap) (fun v => (encodeCircuit p cap).readOutput o v &&
      decide (wire.val = addressMap f v))) = decide (wire.val = ((p.relabel f).output o).val)
    simp only [encodeCircuit_readOutput _ _ hp]
    have ho : (p.output o).val < n+cap := by
      have h := (p.output o).isLt
      have hw := p.program.wire_count
      unfold Circuit.gates at hp
      omega
    rw [rangeAny_onehot _ _ ho, relabel_output_val]

end NuSeal.SourceProgramSerialization
