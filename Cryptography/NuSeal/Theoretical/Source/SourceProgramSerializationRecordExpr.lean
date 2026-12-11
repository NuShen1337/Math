import Theoretical.Source.SourceProgramSerializationRecordBits

/-!
# Concrete NAND expressions for finite syntax-record assembly

Every scan ranges over public wire or capacity bounds. Expressions inspect only
ordinary record bits; they never enumerate assignments of their input bits.
-/
namespace NuSeal.SourceProgramSerialization
open NandArithmetic UniversalNand

namespace RecordExpr

def readSize {input n k cap : Nat} (p : RecordExpr input n k cap) (j : Nat) : Expr input :=
  if h : j < cap+1 then p.size ⟨j,h⟩ else .zero

def readEdge {input n k cap : Nat} (p : RecordExpr input n k cap)
    (side : Bool) (j wire : Nat) : Expr input :=
  if hj : j < cap then if hw : wire < n+cap then p.edge side ⟨j,hj⟩ ⟨wire,hw⟩ else .zero
  else .zero

def readOutput {input n k cap : Nat} (p : RecordExpr input n k cap)
    (o : Fin k) (wire : Nat) : Expr input :=
  if h : wire < n+cap then p.output o ⟨wire,h⟩ else .zero

@[simp] theorem readSize_eval {input n k cap : Nat} (p : RecordExpr input n k cap)
    (j : Nat) (x : Fin input → Bool) :
    (p.readSize j).eval x = (p.eval x).readSize j := by
  simp only [readSize, SyntaxRecord.readSize]
  split <;> rfl

@[simp] theorem readEdge_eval {input n k cap : Nat} (p : RecordExpr input n k cap)
    (side : Bool) (j wire : Nat) (x : Fin input → Bool) :
    (p.readEdge side j wire).eval x = (p.eval x).readEdge side j wire := by
  simp only [readEdge, SyntaxRecord.readEdge]
  split <;> first | rfl | (split <;> rfl)

@[simp] theorem readOutput_eval {input n k cap : Nat} (p : RecordExpr input n k cap)
    (o : Fin k) (wire : Nat) (x : Fin input → Bool) :
    (p.readOutput o wire).eval x = (p.eval x).readOutput o wire := by
  simp only [readOutput, SyntaxRecord.readOutput]
  split <;> rfl

theorem readSize_cost_le {input n k cap C : Nat} (p : RecordExpr input n k cap)
    (h : p.Bounded C) (j : Nat) : (p.readSize j).cost ≤ C := by
  unfold readSize
  split
  · exact h.1 _
  · exact Nat.zero_le C

theorem readEdge_cost_le {input n k cap C : Nat} (p : RecordExpr input n k cap)
    (h : p.Bounded C) (side : Bool) (j wire : Nat) : (p.readEdge side j wire).cost ≤ C := by
  unfold readEdge
  split
  · split
    · exact h.2.1 _ _ _
    · exact Nat.zero_le C
  · exact Nat.zero_le C

theorem readOutput_cost_le {input n k cap C : Nat} (p : RecordExpr input n k cap)
    (h : p.Bounded C) (o : Fin k) (wire : Nat) : (p.readOutput o wire).cost ≤ C := by
  unfold readOutput
  split
  · exact h.2.2 _ _
  · exact Nat.zero_le C

theorem bounded_mono {input n k cap C D : Nat} {p : RecordExpr input n k cap}
    (h : p.Bounded C) (hCD : C ≤ D) : p.Bounded D := by
  exact ⟨fun i => (h.1 i).trans hCD, fun side j wire => (h.2.1 side j wire).trans hCD,
    fun o wire => (h.2.2 o wire).trans hCD⟩

end RecordExpr

/-- A finite public-range OR, compiled to a real finite NAND expression. -/
def rangeAnyExpr {input : Nat} (bound : Nat) (p : Nat → Expr input) : Expr input :=
  Expr.any ((List.range bound).map p)

@[simp] theorem rangeAnyExpr_eval {input : Nat} (bound : Nat) (p : Nat → Expr input)
    (x : Fin input → Bool) :
    (rangeAnyExpr bound p).eval x = rangeAny bound (fun i => (p i).eval x) := by
  simp [rangeAnyExpr, rangeAny, Function.comp_def]

theorem rangeAnyExpr_cost_le {input : Nat} (bound : Nat) (p : Nat → Expr input) (C : Nat)
    (h : ∀ i, i < bound → (p i).cost ≤ C) :
    (rangeAnyExpr bound p).cost ≤ bound * (C+3) := by
  have hh := Expr.cost_any_le ((List.range bound).map p) C (by
    intro e he
    rcases List.mem_map.mp he with ⟨i, hi, rfl⟩
    exact h i (List.mem_range.mp hi))
  simpa [rangeAnyExpr] using hh

def compWireExpr {input n k a : Nat} (p : RecordExpr input n k a)
    (gp v wire : Nat) : Expr input :=
  if hv : v < k then p.readOutput ⟨v,hv⟩ wire
  else boolExpr (decide (wire = n+gp+(v-k)))

@[simp] theorem compWireExpr_eval {input n k a : Nat} (p : RecordExpr input n k a)
    (gp v wire : Nat) (x : Fin input → Bool) :
    (compWireExpr p gp v wire).eval x = recordCompWire (p.eval x) gp v wire := by
  unfold compWireExpr recordCompWire
  split <;> simp

theorem compWireExpr_cost_le {input n k a C : Nat} (p : RecordExpr input n k a)
    (h : p.Bounded C) (gp v wire : Nat) : (compWireExpr p gp v wire).cost ≤ C := by
  unfold compWireExpr
  split
  · exact p.readOutput_cost_le h _ _
  · simp

def compSizeExpr {input n k r a b : Nat} (p : RecordExpr input n k a)
    (q : RecordExpr input k r b) (s : Nat) : Expr input :=
  rangeAnyExpr (a+1) (fun gp => .conj (p.readSize gp)
    (rangeAnyExpr (b+1) (fun gq => .conj (q.readSize gq) (boolExpr (decide (s = gp+gq))))))

def compEdgeExpr {input n k r a b : Nat} (p : RecordExpr input n k a)
    (q : RecordExpr input k r b) (side : Bool) (j wire : Nat) : Expr input :=
  .disj (p.readEdge side j wire)
    (rangeAnyExpr (a+1) (fun gp => .conj (p.readSize gp)
      (rangeAnyExpr b (fun qj => .conj (boolExpr (decide (j = gp+qj)))
        (rangeAnyExpr (k+b) (fun v => .conj (q.readEdge side qj v)
          (compWireExpr p gp v wire)))))))

def compOutputExpr {input n k r a b : Nat} (p : RecordExpr input n k a)
    (q : RecordExpr input k r b) (o : Fin r) (wire : Nat) : Expr input :=
  rangeAnyExpr (a+1) (fun gp => .conj (p.readSize gp)
    (rangeAnyExpr (k+b) (fun v => .conj (q.readOutput o v) (compWireExpr p gp v wire))))

@[simp] theorem compSizeExpr_eval {input n k r a b : Nat} (p : RecordExpr input n k a)
    (q : RecordExpr input k r b) (s : Nat) (x : Fin input → Bool) :
    (compSizeExpr p q s).eval x = recordSizeComp (p.eval x) (q.eval x) s := by
  simp [compSizeExpr, recordSizeComp, Expr.eval]

@[simp] theorem compEdgeExpr_eval {input n k r a b : Nat} (p : RecordExpr input n k a)
    (q : RecordExpr input k r b) (side : Bool) (j wire : Nat) (x : Fin input → Bool) :
    (compEdgeExpr p q side j wire).eval x = recordCompEdge (p.eval x) (q.eval x) side j wire := by
  simp [compEdgeExpr, recordCompEdge, Expr.eval]

@[simp] theorem compOutputExpr_eval {input n k r a b : Nat} (p : RecordExpr input n k a)
    (q : RecordExpr input k r b) (o : Fin r) (wire : Nat) (x : Fin input → Bool) :
    (compOutputExpr p q o wire).eval x = recordCompOutput (p.eval x) (q.eval x) o wire := by
  simp [compOutputExpr, recordCompOutput, Expr.eval]

def composeExpr {input n k r a b : Nat} (p : RecordExpr input n k a)
    (q : RecordExpr input k r b) : RecordExpr input n r (a+b) where
  size s := compSizeExpr p q s.val
  edge side j wire := compEdgeExpr p q side j.val wire.val
  output o wire := compOutputExpr p q o wire.val

@[simp] theorem composeExpr_eval {input n k r a b : Nat} (p : RecordExpr input n k a)
    (q : RecordExpr input k r b) (x : Fin input → Bool) :
    (composeExpr p q).eval x = composeRecord (p.eval x) (q.eval x) := by
  apply SyntaxRecord.ext <;> funext <;> simp [RecordExpr.eval, composeExpr, composeRecord]

/-- Explicit scalar polynomials; the two costs are bounds for the input arrays. -/
def compSizeCost (a b P Q : Nat) : Nat := (a+1)*(P+(b+1)*(Q+5)+5)
def compEdgeCost (k a b P Q : Nat) : Nat :=
  P+(a+1)*(P+b*((k+b)*(Q+P+5)+5)+5)+3
def compOutputCost (k a b P Q : Nat) : Nat := (a+1)*(P+(k+b)*(Q+P+5)+5)
def composeCost (k a b P Q : Nat) : Nat :=
  compSizeCost a b P Q + compEdgeCost k a b P Q + compOutputCost k a b P Q

theorem compSizeExpr_cost_le {input n k r a b P Q : Nat} (p : RecordExpr input n k a)
    (q : RecordExpr input k r b) (hp : p.Bounded P) (hq : q.Bounded Q) (s : Nat) :
    (compSizeExpr p q s).cost ≤ compSizeCost a b P Q := by
  unfold compSizeExpr compSizeCost
  apply rangeAnyExpr_cost_le _ _ (P+(b+1)*(Q+5)+2)
  intro gp _
  have hi : (rangeAnyExpr (b+1) (fun gq =>
      Expr.conj (q.readSize gq) (boolExpr (decide (s = gp+gq))))).cost ≤ (b+1)*(Q+5) := by
    apply rangeAnyExpr_cost_le _ _ (Q+2)
    intro gq _
    simp only [Expr.cost, boolExpr_cost, add_zero]
    exact Nat.add_le_add_right (q.readSize_cost_le hq gq) 2
  change (p.readSize gp).cost + _ + 2 ≤ _
  exact Nat.add_le_add_right (Nat.add_le_add (p.readSize_cost_le hp gp) hi) 2

theorem compOutputExpr_cost_le {input n k r a b P Q : Nat} (p : RecordExpr input n k a)
    (q : RecordExpr input k r b) (hp : p.Bounded P) (hq : q.Bounded Q) (o : Fin r) (wire : Nat) :
    (compOutputExpr p q o wire).cost ≤ compOutputCost k a b P Q := by
  unfold compOutputExpr compOutputCost
  apply rangeAnyExpr_cost_le _ _ (P+(k+b)*(Q+P+5)+2)
  intro gp _
  have hi : (rangeAnyExpr (k+b) (fun v => Expr.conj (q.readOutput o v)
      (compWireExpr p gp v wire))).cost ≤ (k+b)*(Q+P+5) := by
    apply rangeAnyExpr_cost_le _ _ (Q+P+2)
    intro v _
    exact Nat.add_le_add_right (Nat.add_le_add
      (q.readOutput_cost_le hq o v) (compWireExpr_cost_le p hp gp v wire)) 2
  exact Nat.add_le_add_right (Nat.add_le_add (p.readSize_cost_le hp gp) hi) 2

theorem compEdgeExpr_cost_le {input n k r a b P Q : Nat} (p : RecordExpr input n k a)
    (q : RecordExpr input k r b) (hp : p.Bounded P) (hq : q.Bounded Q)
    (side : Bool) (j wire : Nat) :
    (compEdgeExpr p q side j wire).cost ≤ compEdgeCost k a b P Q := by
  unfold compEdgeExpr compEdgeCost
  apply Nat.add_le_add_right
  apply Nat.add_le_add (p.readEdge_cost_le hp side j wire)
  apply rangeAnyExpr_cost_le _ _ (P+b*((k+b)*(Q+P+5)+5)+2)
  intro gp _
  apply Nat.add_le_add_right
  apply Nat.add_le_add (p.readSize_cost_le hp gp)
  apply rangeAnyExpr_cost_le _ _ ((k+b)*(Q+P+5)+2)
  intro qj _
  simp only [Expr.cost, boolExpr_cost, zero_add]
  apply Nat.add_le_add_right
  apply rangeAnyExpr_cost_le _ _ (Q+P+2)
  intro v _
  exact Nat.add_le_add_right (Nat.add_le_add
    (q.readEdge_cost_le hq side qj v) (compWireExpr_cost_le p hp gp v wire)) 2

theorem composeExpr_bounded {input n k r a b P Q : Nat} (p : RecordExpr input n k a)
    (q : RecordExpr input k r b) (hp : p.Bounded P) (hq : q.Bounded Q) :
    (composeExpr p q).Bounded (composeCost k a b P Q) := by
  refine ⟨fun s => ?_, fun side j wire => ?_, fun o wire => ?_⟩
  · exact (compSizeExpr_cost_le p q hp hq s.val).trans (by unfold composeCost; omega)
  · exact (compEdgeExpr_cost_le p q hp hq side j.val wire.val).trans (by unfold composeCost; omega)
  · exact (compOutputExpr_cost_le p q hp hq o wire.val).trans (by unfold composeCost; omega)

def resizeExpr {input n k a : Nat} (p : RecordExpr input n k a) (cap : Nat) :
    RecordExpr input n k cap where
  size s := p.readSize s.val
  edge side j wire := p.readEdge side j.val wire.val
  output o wire := p.readOutput o wire.val

@[simp] theorem resizeExpr_eval {input n k a : Nat} (p : RecordExpr input n k a)
    (cap : Nat) (x : Fin input → Bool) :
    (resizeExpr p cap).eval x = resizeRecord (p.eval x) cap := by
  apply SyntaxRecord.ext <;> funext <;> simp [RecordExpr.eval, resizeExpr, resizeRecord]

theorem resizeExpr_bounded {input n k a C : Nat} (p : RecordExpr input n k a)
    (hp : p.Bounded C) (cap : Nat) : (resizeExpr p cap).Bounded C :=
  ⟨fun s => p.readSize_cost_le hp s.val, fun side j wire => p.readEdge_cost_le hp side j.val wire.val,
    fun o wire => p.readOutput_cost_le hp o wire.val⟩

def keepInputsExpr {input n k cap : Nat} (p : RecordExpr input n k cap) :
    RecordExpr input n n cap where
  size := p.size
  edge := p.edge
  output i wire := boolExpr (decide (wire.val = i.val))

@[simp] theorem keepInputsExpr_eval {input n k cap : Nat} (p : RecordExpr input n k cap)
    (x : Fin input → Bool) : (keepInputsExpr p).eval x = keepInputsRecord (p.eval x) := by
  apply SyntaxRecord.ext <;> funext <;> simp [RecordExpr.eval, keepInputsExpr, keepInputsRecord]

theorem keepInputsExpr_bounded {input n k cap C : Nat} (p : RecordExpr input n k cap)
    (hp : p.Bounded C) : (keepInputsExpr p).Bounded C := by
  refine ⟨hp.1, hp.2.1, ?_⟩
  intro i wire
  simp [keepInputsExpr]

def fanoutExpr {input n k r a b : Nat} (p : RecordExpr input n k a)
    (q : RecordExpr input n r b) : RecordExpr input n (k+r) (a+b) where
  size := (composeExpr (keepInputsExpr p) q).size
  edge := (composeExpr (keepInputsExpr p) q).edge
  output := Fin.append (fun i wire => p.readOutput i wire.val)
    (composeExpr (keepInputsExpr p) q).output

@[simp] theorem fanoutExpr_eval {input n k r a b : Nat} (p : RecordExpr input n k a)
    (q : RecordExpr input n r b) (x : Fin input → Bool) :
    (fanoutExpr p q).eval x = fanoutRecord (p.eval x) (q.eval x) := by
  have he := composeExpr_eval (keepInputsExpr p) q x
  rw [keepInputsExpr_eval] at he
  apply SyntaxRecord.ext
  · exact congrArg (fun z : SyntaxRecord n r (a+b) => z.size) he
  · exact congrArg (fun z : SyntaxRecord n r (a+b) => z.edge) he
  · funext i wire
    refine Fin.addCases (fun o => ?_) (fun o => ?_) i
    · simp [RecordExpr.eval, fanoutExpr, fanoutRecord]
    · simpa only [RecordExpr.eval, fanoutExpr, fanoutRecord, Fin.append_right] using
        congrFun (congrFun (congrArg (fun z : SyntaxRecord n r (a+b) => z.output) he) o) wire

theorem fanoutExpr_bounded {input n k r a b P Q : Nat} (p : RecordExpr input n k a)
    (q : RecordExpr input n r b) (hp : p.Bounded P) (hq : q.Bounded Q) :
    (fanoutExpr p q).Bounded (P+composeCost n a b P Q) := by
  have hc := composeExpr_bounded (keepInputsExpr p) q (keepInputsExpr_bounded p hp) hq
  refine ⟨fun s => (hc.1 s).trans (Nat.le_add_left _ _),
    fun side j wire => (hc.2.1 side j wire).trans (Nat.le_add_left _ _), ?_⟩
  intro i wire
  refine Fin.addCases (fun o => ?_) (fun o => ?_) i
  · simpa only [fanoutExpr, Fin.append_left] using
      (p.readOutput_cost_le hp o wire.val).trans (Nat.le_add_right _ _)
  · simpa only [fanoutExpr, Fin.append_right] using
      (hc.2.2 o wire).trans (Nat.le_add_left _ _)

def mapOutputExpr {input n k cap r : Nat} (p : RecordExpr input n k cap) (f : Fin r → Fin k) :
    RecordExpr input n r cap where
  size := p.size
  edge := p.edge
  output := p.output ∘ f

@[simp] theorem mapOutputExpr_eval {input n k cap r : Nat} (p : RecordExpr input n k cap)
    (f : Fin r → Fin k) (x : Fin input → Bool) :
    (mapOutputExpr p f).eval x = mapOutputRecord (p.eval x) f := rfl

theorem mapOutputExpr_bounded {input n k cap r C : Nat} (p : RecordExpr input n k cap)
    (hp : p.Bounded C) (f : Fin r → Fin k) : (mapOutputExpr p f).Bounded C :=
  ⟨hp.1, hp.2.1, fun o wire => hp.2.2 (f o) wire⟩

def relabelExpr {input n k cap r : Nat} (p : RecordExpr input n k cap) (f : Fin n → Fin r) :
    RecordExpr input r k cap where
  size := p.size
  edge side j wire := rangeAnyExpr (n+cap) (fun v =>
    .conj (p.readEdge side j.val v) (boolExpr (decide (wire.val = addressMap f v))))
  output o wire := rangeAnyExpr (n+cap) (fun v =>
    .conj (p.readOutput o v) (boolExpr (decide (wire.val = addressMap f v))))

@[simp] theorem relabelExpr_eval {input n k cap r : Nat} (p : RecordExpr input n k cap)
    (f : Fin n → Fin r) (x : Fin input → Bool) :
    (relabelExpr p f).eval x = relabelRecord (p.eval x) f := by
  apply SyntaxRecord.ext <;> funext <;>
    simp [RecordExpr.eval, relabelExpr, relabelRecord, Expr.eval]

theorem relabelExpr_bounded {input n k cap r C : Nat} (p : RecordExpr input n k cap)
    (hp : p.Bounded C) (f : Fin n → Fin r) :
    (relabelExpr p f).Bounded (C+(n+cap)*(C+5)) := by
  refine ⟨fun s => (hp.1 s).trans (Nat.le_add_right _ _), ?_, ?_⟩
  · intro side j wire
    apply le_trans (b := (n+cap)*(C+5)) _ (Nat.le_add_left _ _)
    apply rangeAnyExpr_cost_le _ _ (C+2)
    intro v _
    simp only [Expr.cost, boolExpr_cost, add_zero]
    exact Nat.add_le_add_right (p.readEdge_cost_le hp side j.val v) 2
  · intro o wire
    apply le_trans (b := (n+cap)*(C+5)) _ (Nat.le_add_left _ _)
    apply rangeAnyExpr_cost_le _ _ (C+2)
    intro v _
    simp only [Expr.cost, boolExpr_cost, add_zero]
    exact Nat.add_le_add_right (p.readOutput_cost_le hp o v) 2

/-- A literal NAND mux, including its selector negation. -/
def muxExpr {input : Nat} (bit yes no : Expr input) : Expr input :=
  .nand (.nand bit yes) (.nand (.neg bit) no)

@[simp] theorem muxExpr_eval {input : Nat} (bit yes no : Expr input) (x : Fin input → Bool) :
    (muxExpr bit yes no).eval x = if bit.eval x then yes.eval x else no.eval x := by
  simp only [muxExpr, Expr.eval]
  cases bit.eval x <;> cases yes.eval x <;> cases no.eval x <;> rfl

theorem muxExpr_cost {input : Nat} (bit yes no : Expr input) :
    (muxExpr bit yes no).cost = 2*bit.cost+yes.cost+no.cost+4 := by
  simp only [muxExpr, Expr.cost]
  omega

def chooseExpr {input n k a b : Nat} (bit : Expr input) (yes : RecordExpr input n k a)
    (no : RecordExpr input n k b) : RecordExpr input n k (a+b) where
  size i := muxExpr bit (yes.readSize i.val) (no.readSize i.val)
  edge side j wire := muxExpr bit (yes.readEdge side j.val wire.val) (no.readEdge side j.val wire.val)
  output o wire := muxExpr bit (yes.readOutput o wire.val) (no.readOutput o wire.val)

@[simp] theorem chooseExpr_eval {input n k a b : Nat} (bit : Expr input)
    (yes : RecordExpr input n k a) (no : RecordExpr input n k b) (x : Fin input → Bool) :
    (chooseExpr bit yes no).eval x = chooseRecord (bit.eval x) (yes.eval x) (no.eval x) := by
  cases hb : bit.eval x <;>
    apply SyntaxRecord.ext <;> funext <;>
    simp [RecordExpr.eval, chooseExpr, chooseRecord, resizeRecord, hb]

theorem chooseExpr_bounded {input n k a b T P Q : Nat} (bit : Expr input)
    (yes : RecordExpr input n k a) (no : RecordExpr input n k b)
    (ht : bit.cost ≤ T) (hp : yes.Bounded P) (hq : no.Bounded Q) :
    (chooseExpr bit yes no).Bounded (2*T+P+Q+4) := by
  have h := Nat.mul_le_mul_left 2 ht
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [chooseExpr, muxExpr_cost]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h
      (yes.readSize_cost_le hp i.val)) (no.readSize_cost_le hq i.val)) 4
  · intro side j wire
    simp only [chooseExpr, muxExpr_cost]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h
      (yes.readEdge_cost_le hp side j.val wire.val)) (no.readEdge_cost_le hq side j.val wire.val)) 4
  · intro o wire
    simp only [chooseExpr, muxExpr_cost]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h
      (yes.readOutput_cost_le hp o wire.val)) (no.readOutput_cost_le hq o wire.val)) 4

end NuSeal.SourceProgramSerialization
