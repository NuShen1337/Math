import Theoretical.Source.SourceProgramSerializationRecordBits

-- Lean 4.35 compatibility: retain pre-4.35 definitional matching in proofs.
set_option backward.isDefEq.respectTransparency false

/-!
# Exact output-tied padding of a finite source syntax record

Only the polynomial-size one-hot size array is scanned. The generated circuit
reads ordinary packed record bits and synthesizes its own constant pins.
-/
namespace NuSeal.SourceProgramSerialization
open Compiler NandArithmetic UniversalNand
open scoped BigOperators

/-- A public gate slot is padding when the recorded actual size is at most it. -/
def recordPadding {n cap : Nat} (p : SyntaxRecord n 1 cap) (j : Nat) : Bool :=
  rangeAny (cap+1) (fun g => p.readSize g && decide (g ≤ j))

/-- The final descriptor retains original edges and ties every padding gate to
exactly the original output wire. -/
def paddedRecord {n cap : Nat} (p : SyntaxRecord n 1 cap) (target : Nat) : Descriptor n target where
  left j wire := p.readEdge false j.val wire.val ||
    (recordPadding p j.val && p.readOutput 0 wire.val)
  right j wire := p.readEdge true j.val wire.val ||
    (recordPadding p j.val && p.readOutput 0 wire.val)
  output wire := p.readOutput 0 wire.val

@[simp] theorem recordPadding_encode {n : Nat} (c : Circuit n 1) (cap : Nat)
    (hc : c.gates ≤ cap) (j : Nat) :
    recordPadding (encodeCircuit c cap) j = decide (c.gates ≤ j) := by
  simp only [recordPadding, encodeCircuit_readSize _ _ hc]
  exact rangeAny_onehot _ _ (by omega) _

private theorem descriptor_eq_of_fields {n t : Nat} {a b : Descriptor n t}
    (hl : a.left = b.left) (hr : a.right = b.right) (ho : a.output = b.output) : a = b := by
  cases a
  cases b
  cases hl
  cases hr
  cases ho
  rfl

/-- Literal typed-code padding, including its cast, is recovered from the bits. -/
theorem paddedRecord_encode {n : Nat} (c : Circuit n 1) (cap target : Nat)
    (hc : c.gates ≤ cap) (ht : c.gates ≤ target) :
    paddedRecord (encodeCircuit c cap) target =
      (SourceCircuitCompiler.castCode (Nat.add_sub_of_le ht)
        ((Code.ofProgram c.program (c.output 0)).pad (target-c.gates))).serialize := by
  let code := SourceCircuitCompiler.castCode (Nat.add_sub_of_le ht)
    ((Code.ofProgram c.program (c.output 0)).pad (target-c.gates))
  have he : codeEdges code = edges c.program ++
      List.replicate (target-c.gates) ((c.output 0).val, (c.output 0).val) := by
    simp [code]
  have hselect (side : Bool) (j : Fin target) (wire : Fin (wireCount n target)) :
      rawEdgeSelect (codeEdges code) side j.val wire.val =
        ((encodeCircuit c cap).readEdge side j.val wire.val ||
          (recordPadding (encodeCircuit c cap) j.val &&
            (encodeCircuit c cap).readOutput 0 wire.val)) := by
    rw [he, rawEdgeSelect_pad]
    · simp only [encodeCircuit_readEdge _ _ hc, encodeCircuit_readOutput _ _ hc,
        recordPadding_encode _ _ hc, edges_length, Circuit.gates, Bool.decide_and]
    · rw [edges_length]
      have hj := j.isLt
      change c.gates + (target-c.gates) > j.val
      omega
  have hl : (paddedRecord (encodeCircuit c cap) target).left = code.serialize.left := by
    funext j wire
    exact (hselect false j wire).symm.trans (rawEdgeSelect_code_left code j wire)
  have hr : (paddedRecord (encodeCircuit c cap) target).right = code.serialize.right := by
    funext j wire
    exact (hselect true j wire).symm.trans (rawEdgeSelect_code_right code j wire)
  have ho : (paddedRecord (encodeCircuit c cap) target).output = code.serialize.output := by
    funext wire
    simp [paddedRecord, encodeCircuit_readOutput _ _ hc, code]
  exact descriptor_eq_of_fields hl hr ho

/-- Specialization to the existing source/point endpoint, preserving its code. -/
theorem paddedRecord_source {r d t : Nat} (B F cap : Nat)
    (p : SourceProgram (SourcePaddingCircuit.Instance r t) (SourceEncoding.bitLength r d B))
    (hc : (SourcePaddingCircuit.programCircuit B F p).gates ≤ cap) :
    (paddedRecord (encodeCircuit (SourcePaddingCircuit.programCircuit B F p) cap)
      (SourcePaddingCircuit.capacity r d t B)).bits = SourcePaddingCircuit.description B F p := by
  rw [paddedRecord_encode _ _ _ hc (SourcePaddingCircuit.programCircuit_gates_le B F p)]
  rfl

/-- Total coordinate reads are only static expression selection. -/
def paddingReadEdgeExpr {input n cap : Nat} (p : RecordExpr input n 1 cap)
    (side : Bool) (j wire : Nat) : Expr input :=
  if hj : j < cap then if hw : wire < n+cap then p.edge side ⟨j,hj⟩ ⟨wire,hw⟩ else .zero
  else .zero

def paddingReadOutputExpr {input n cap : Nat} (p : RecordExpr input n 1 cap)
    (wire : Nat) : Expr input :=
  if hw : wire < n+cap then p.output 0 ⟨wire,hw⟩ else .zero

def recordPaddingExpr {input n cap : Nat} (p : RecordExpr input n 1 cap)
    (j : Nat) : Expr input :=
  Expr.any ((List.finRange (cap+1)).map (fun g =>
    .conj (p.size g) (boolExpr (decide (g.val ≤ j)))))

def paddedEdgeExpr {input n cap : Nat} (p : RecordExpr input n 1 cap)
    (side : Bool) (j wire : Nat) : Expr input :=
  .disj (paddingReadEdgeExpr p side j wire)
    (.conj (recordPaddingExpr p j) (paddingReadOutputExpr p wire))

def paddedRecordExpr {input n cap : Nat} (p : RecordExpr input n 1 cap) (target : Nat) :
    Fin (descriptionBits n target) → Expr input :=
  descriptorFamily n target (fun j wire => paddedEdgeExpr p false j.val wire.val)
    (fun j wire => paddedEdgeExpr p true j.val wire.val)
    (fun wire => paddingReadOutputExpr p wire.val)

@[simp] theorem paddingReadEdgeExpr_eval {input n cap : Nat} (p : RecordExpr input n 1 cap)
    (side : Bool) (j wire : Nat) (x : Fin input → Bool) :
    (paddingReadEdgeExpr p side j wire).eval x = (p.eval x).readEdge side j wire := by
  unfold paddingReadEdgeExpr SyntaxRecord.readEdge
  split_ifs <;> rfl

@[simp] theorem paddingReadOutputExpr_eval {input n cap : Nat} (p : RecordExpr input n 1 cap)
    (wire : Nat) (x : Fin input → Bool) :
    (paddingReadOutputExpr p wire).eval x = (p.eval x).readOutput 0 wire := by
  unfold paddingReadOutputExpr SyntaxRecord.readOutput
  split_ifs <;> rfl

@[simp] theorem recordPaddingExpr_eval {input n cap : Nat} (p : RecordExpr input n 1 cap)
    (j : Nat) (x : Fin input → Bool) :
    (recordPaddingExpr p j).eval x = recordPadding (p.eval x) j := by
  have he (g : Fin (cap+1)) :
      (Expr.conj (p.size g) (boolExpr (decide (g.val ≤ j)))).eval x =
        ((p.size g).eval x && decide (g.val ≤ j)) := by
    change ((p.size g).eval x && (boolExpr (decide (g.val ≤ j))).eval x) = _
    rw [boolExpr_eval]
  apply Bool.eq_iff_iff.mpr
  simp only [recordPaddingExpr, Expr.eval_any, List.any_map, List.any_eq_true,
    List.mem_finRange, true_and, Function.comp_def, he, Bool.and_eq_true, decide_eq_true_eq,
    recordPadding, rangeAny_true_iff]
  constructor
  · rintro ⟨g, hg, hj⟩
    exact ⟨g.val, g.isLt, by simpa [SyntaxRecord.readSize, RecordExpr.eval, g.isLt] using hg, hj⟩
  · rintro ⟨g, hg, hsize, hj⟩
    exact ⟨⟨g,hg⟩, by simpa [SyntaxRecord.readSize, RecordExpr.eval, hg] using hsize, hj⟩

@[simp] theorem paddedEdgeExpr_eval {input n cap : Nat} (p : RecordExpr input n 1 cap)
    (side : Bool) (j wire : Nat) (x : Fin input → Bool) :
    (paddedEdgeExpr p side j wire).eval x =
      ((p.eval x).readEdge side j wire || (recordPadding (p.eval x) j && (p.eval x).readOutput 0 wire)) := by
  simp only [paddedEdgeExpr, Expr.eval, paddingReadEdgeExpr_eval,
    recordPaddingExpr_eval, paddingReadOutputExpr_eval]

@[simp] theorem paddedRecordExpr_eval {input n cap : Nat} (p : RecordExpr input n 1 cap)
    (target : Nat) (x : Fin input → Bool) (i : Fin (descriptionBits n target)) :
    (paddedRecordExpr p target i).eval x = (paddedRecord (p.eval x) target).bits i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [paddedRecordExpr, descriptorFamily, Fin.append_left, paddedEdgeExpr_eval,
      paddedRecord, Descriptor.bits]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [paddedRecordExpr, descriptorFamily, Fin.append_right, Fin.append_left,
        paddedEdgeExpr_eval, paddedRecord, Descriptor.bits]
    · simp only [paddedRecordExpr, descriptorFamily, Fin.append_right,
        paddingReadOutputExpr_eval, paddedRecord, Descriptor.bits]

/-- An explicit polynomial bound for each final serialized selector. -/
def paddingExprBound (cap cost : Nat) : Nat := (cap+1)*(cost+5)+2*cost+5

theorem paddingReadEdgeExpr_cost_le {input n cap : Nat} (p : RecordExpr input n 1 cap)
    (cost : Nat) (hp : p.Bounded cost) (side : Bool) (j wire : Nat) :
    (paddingReadEdgeExpr p side j wire).cost ≤ cost := by
  unfold paddingReadEdgeExpr
  split_ifs
  · exact hp.2.1 _ _ _
  · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem paddingReadOutputExpr_cost_le {input n cap : Nat} (p : RecordExpr input n 1 cap)
    (cost : Nat) (hp : p.Bounded cost) (wire : Nat) :
    (paddingReadOutputExpr p wire).cost ≤ cost := by
  unfold paddingReadOutputExpr
  split_ifs
  · exact hp.2.2 _ _
  · exact Nat.zero_le _

theorem recordPaddingExpr_cost_le {input n cap : Nat} (p : RecordExpr input n 1 cap)
    (cost : Nat) (hp : p.Bounded cost) (j : Nat) :
    (recordPaddingExpr p j).cost ≤ (cap+1)*(cost+5) := by
  have h := Expr.cost_any_le ((List.finRange (cap+1)).map (fun g =>
    Expr.conj (p.size g) (boolExpr (decide (g.val ≤ j))))) (cost+2) (by
      intro e he
      rcases List.mem_map.mp he with ⟨g, _, rfl⟩
      simp only [Expr.cost, boolExpr_cost, Nat.add_zero]
      exact Nat.add_le_add_right (hp.1 g) 2)
  simpa only [List.length_map, List.length_finRange, Nat.add_assoc, recordPaddingExpr] using h

theorem paddedEdgeExpr_cost_le {input n cap : Nat} (p : RecordExpr input n 1 cap)
    (cost : Nat) (hp : p.Bounded cost) (side : Bool) (j wire : Nat) :
    (paddedEdgeExpr p side j wire).cost ≤ paddingExprBound cap cost := by
  have he := paddingReadEdgeExpr_cost_le p cost hp side j wire
  have ho := paddingReadOutputExpr_cost_le p cost hp wire
  have hs := recordPaddingExpr_cost_le p cost hp j
  simp only [paddedEdgeExpr, Expr.cost, paddingExprBound]
  omega

theorem paddedRecordExpr_cost_le {input n cap : Nat} (p : RecordExpr input n 1 cap)
    (cost : Nat) (hp : p.Bounded cost) (target : Nat) (i : Fin (descriptionBits n target)) :
    (paddedRecordExpr p target i).cost ≤ paddingExprBound cap cost := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [paddedRecordExpr, descriptorFamily, Fin.append_left]
    exact paddedEdgeExpr_cost_le p cost hp _ _ _
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [paddedRecordExpr, descriptorFamily, Fin.append_right, Fin.append_left]
      exact paddedEdgeExpr_cost_le p cost hp _ _ _
    · simp only [paddedRecordExpr, descriptorFamily, Fin.append_right]
      exact (paddingReadOutputExpr_cost_le p cost hp _).trans (by unfold paddingExprBound; omega)

/-- Every coordinate is an ordinary input bit. The two trailing constants are
not used as record data and will be generated internally. -/
def paddingInputExpr (n cap : Nat) : RecordExpr (recordLength n 1 cap+2) n 1 cap :=
  RecordExpr.vars (recordLength n 1 cap+2) n 1 cap (fun i => i.castAdd 2)

@[simp] theorem paddingInputExpr_eval (n cap : Nat) (x : Fin (recordLength n 1 cap) → Bool) :
    (paddingInputExpr n cap).eval (KESelectorCircuit.pinned x) = SyntaxRecord.ofBits n 1 cap x := by
  rw [paddingInputExpr, RecordExpr.eval_vars]
  congr 1
  funext i
  exact KESelectorCircuit.pinned_left x i

@[simp] theorem paddingInputExpr_bounded (n cap : Nat) : (paddingInputExpr n cap).Bounded 0 :=
  RecordExpr.vars_bounded _ _ _ _ _

def paddingPinnedGenerator (n cap target : Nat) :
    Circuit (recordLength n 1 cap+2) (descriptionBits n target) :=
  Circuit.bundle (fun i => (paddedRecordExpr (paddingInputExpr n cap) target i).compile
    (KESelectorCircuit.zero (recordLength n 1 cap)) (KESelectorCircuit.one (recordLength n 1 cap)))

theorem paddingPinnedGenerator_eval (n cap target : Nat) (x : Fin (recordLength n 1 cap) → Bool) :
    (paddingPinnedGenerator n cap target).eval (KESelectorCircuit.pinned x) =
      (paddedRecord (SyntaxRecord.ofBits n 1 cap x) target).bits := by
  funext i
  rw [paddingPinnedGenerator, Circuit.eval_bundle]
  rw [Expr.compile_eval _ _ _ _ (KESelectorCircuit.pinned_zero x) (KESelectorCircuit.pinned_one x),
    paddedRecordExpr_eval, paddingInputExpr_eval]

theorem paddingPinnedGenerator_gates_le (n cap target : Nat) :
    (paddingPinnedGenerator n cap target).gates ≤
      descriptionBits n target * paddingExprBound cap 0 := by
  rw [paddingPinnedGenerator, Circuit.gates_bundle]
  calc
    _ ≤ ∑ _i : Fin (descriptionBits n target), paddingExprBound cap 0 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Expr.compile_gates]
      exact paddedRecordExpr_cost_le _ 0 (paddingInputExpr_bounded n cap) target i
    _ = _ := by simp

/-- The size array always has a bit, including at zero public capacity. -/
def paddingSeed (n cap : Nat) : Fin (recordLength n 1 cap) :=
  ⟨0, by unfold recordLength; omega⟩

/-- The complete finite NAND serializer from unrestricted packed record bits. -/
def paddingGenerator (n cap target : Nat) :
    Circuit (recordLength n 1 cap) (descriptionBits n target) :=
  ((Circuit.select id).fanout (KESelectorCircuit.constants (paddingSeed n cap))).comp
    (paddingPinnedGenerator n cap target)

theorem paddingGenerator_eval (n cap target : Nat) (x : Fin (recordLength n 1 cap) → Bool) :
    (paddingGenerator n cap target).eval x =
      (paddedRecord (SyntaxRecord.ofBits n 1 cap x) target).bits := by
  simp only [paddingGenerator, Circuit.eval_comp, Circuit.eval_fanout, Circuit.eval_select,
    Function.comp_id, KESelectorCircuit.constants_eval]
  exact paddingPinnedGenerator_eval n cap target x

/-- Bit-for-bit equality to the original padded syntax, not just its semantics. -/
theorem paddingGenerator_encode {n : Nat} (c : Circuit n 1) (cap target : Nat)
    (hc : c.gates ≤ cap) (ht : c.gates ≤ target) :
    (paddingGenerator n cap target).eval (encodeCircuit c cap).bits =
      (SourceCircuitCompiler.castCode (Nat.add_sub_of_le ht)
        ((Code.ofProgram c.program (c.output 0)).pad (target-c.gates))).serialize.bits := by
  rw [paddingGenerator_eval, SyntaxRecord.ofBits_bits, paddedRecord_encode _ _ _ hc ht]

theorem paddingGenerator_source {r d t : Nat} (B F cap : Nat)
    (p : SourceProgram (SourcePaddingCircuit.Instance r t) (SourceEncoding.bitLength r d B))
    (hc : (SourcePaddingCircuit.programCircuit B F p).gates ≤ cap) :
    (paddingGenerator (SourceEncoding.bitLength r d B+2) cap (SourcePaddingCircuit.capacity r d t B)).eval
      (encodeCircuit (SourcePaddingCircuit.programCircuit B F p) cap).bits =
        SourcePaddingCircuit.description B F p := by
  rw [paddingGenerator_eval, SyntaxRecord.ofBits_bits]
  exact paddedRecord_source B F cap p hc

theorem paddingGenerator_gates_le (n cap target : Nat) :
    (paddingGenerator n cap target).gates ≤
      3 + descriptionBits n target * paddingExprBound cap 0 := by
  simp only [paddingGenerator, Circuit.gates_comp, Circuit.gates_fanout, Circuit.gates_select,
    KESelectorCircuit.constants_gates, zero_add]
  exact Nat.add_le_add_left (paddingPinnedGenerator_gates_le n cap target) 3

/-- Fully expanded public polynomial, with no enumeration of possible records. -/
theorem paddingGenerator_gates_le_polynomial (n cap target : Nat) :
    (paddingGenerator n cap target).gates ≤
      3 + (2*target+1)*(n+target)*(5*cap+10) := by
  have h := paddingGenerator_gates_le n cap target
  calc
    _ ≤ 3 + descriptionBits n target * paddingExprBound cap 0 := h
    _ = _ := by rw [descriptionBits_polynomial]; unfold paddingExprBound; ring

end NuSeal.SourceProgramSerialization
