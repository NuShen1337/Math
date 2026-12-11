import Theoretical.Hierarchy.Advice.BoundedFanInCompilerModel
import Theoretical.Machines.Circuits.UnboundedFormula
import Theoretical.Machines.Circuits.BooleanCircuit
import Theoretical.Machines.Circuits.CircuitWork

open scoped BigOperators

namespace NPOracle.LocalArithmetization.BoundedFanInCompiler

set_option backward.isDefEq.respectTransparency false

private theorem append_prefix_values {n : Nat} (b : Builder n) (g : Gate (n + b.count)) (input : Fin n → Bool)
    (k : Nat) (hk : k ≤ b.count) :
    (b.appendGate g).prefixValues input k (hk.trans (Nat.le_succ _)) = b.prefixValues input k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Builder.prefixValues, Builder.prefixValues, ih (Nat.le_of_succ_le hk)]
    have hgate : (b.appendGate g).gate ⟨k, hk.trans (Nat.le_succ b.count)⟩ = b.gate ⟨k, hk⟩ := by
      change Fin.lastCases (motive := fun j : Fin (b.count + 1) => Gate (n + j.val)) g b.gate
        (Fin.castSucc (⟨k, hk⟩ : Fin b.count)) = _
      rw [Fin.lastCases_castSucc]
    rw [hgate]

private theorem append_values {n : Nat} (b : Builder n) (g : Gate (n + b.count)) (input : Fin n → Bool) :
    (b.appendGate g).values input = Fin.snoc (b.values input) (g.formula.eval (b.values input)) := by
  change Fin.snoc (α := fun _ => Bool) ((b.appendGate g).prefixValues input b.count (Nat.le_succ _))
    (((b.appendGate g).gate (Fin.last b.count)).formula.eval ((b.appendGate g).prefixValues input b.count (Nat.le_succ _))) = _
  rw [append_prefix_values b g input b.count le_rfl]
  have he : (b.appendGate g).gate (Fin.last b.count) = g := by
    change Fin.lastCases (motive := fun j : Fin (b.count + 1) => Gate (n + j.val)) g b.gate (Fin.last b.count) = g
    rw [Fin.lastCases_last]
  rw [he]
  rfl

namespace Emission

variable {n : Nat} {b : Builder n}

private def Keeps (e : Emission b) (input : Fin n → Bool) : Prop :=
  ∀ w, e.built.values input (e.readWire w) = b.values input w

private def resultValue (e : Emission b) (input : Fin n → Bool) : Bool := e.built.values input e.result

private theorem from_wire_keeps (input : Fin n → Bool) (wire : Fin (n + b.count)) :
    (fromWire wire).Keeps input := fun _ => rfl

private theorem append_keeps {e : Emission b} {input : Fin n → Bool} (he : e.Keeps input)
    (g : Gate (n + e.built.count)) : (e.append g).Keeps input := by
  intro wire
  change (e.built.appendGate g).values input ((e.readWire wire).castSucc) = _
  rw [append_values, Fin.snoc_castSucc]
  exact he wire

private theorem append_result (e : Emission b) (input : Fin n → Bool) (g : Gate (n + e.built.count)) :
    (e.append g).resultValue input = g.formula.eval (e.built.values input) := by
  change (e.built.appendGate g).values input (Fin.last _) = _
  rw [append_values]
  exact Fin.snoc_last _ _

private theorem join_keeps {a : Emission b} {e : Emission a.built} {input : Fin n → Bool}
    (ha : a.Keeps input) (he : e.Keeps input) : (a.join e).Keeps input := by
  intro wire
  change e.built.values input (e.readWire (a.readWire wire)) = _
  rw [he, ha]

private theorem binary_keeps {a : Emission b} {e : Emission a.built} {input : Fin n → Bool}
    (ha : a.Keeps input) (he : e.Keeps input) (gate : {m : Nat} → Fin m → Fin m → Gate m) :
    (a.binary e gate).Keeps input := join_keeps ha (append_keeps he _)

private theorem binary_result {a : Emission b} {e : Emission a.built} {input : Fin n → Bool}
    (he : e.Keeps input) (gate : {m : Nat} → Fin m → Fin m → Gate m) (op : Bool → Bool → Bool)
    (hgate : ∀ {m : Nat} (i j : Fin m) (v : Fin m → Bool), (gate i j).formula.eval v = op (v i) (v j)) :
    (a.binary e gate).resultValue input = op (a.resultValue input) (e.resultValue input) := by
  change (e.append (gate (e.readWire a.result) e.result)).resultValue input = _
  rw [append_result, hgate, he a.result]
  rfl

end Emission

private theorem emit_formula_correct {n k : Nat} (p : BoolFormula (Fin k)) (b : Builder n)
    (read : Fin k → Fin (n + b.count)) (input : Fin n → Bool) :
    let e := emitFormula b read p
    e.Keeps input ∧ e.resultValue input = p.eval (fun i => b.values input (read i)) := by
  induction p generalizing b with
  | literal bit =>
    dsimp only [emitFormula]
    constructor
    · intro wire
      change (b.appendGate (.literal bit)).values input wire.castSucc = _
      rw [append_values, Fin.snoc_castSucc]
    · change (b.appendGate (.literal bit)).values input (Fin.last _) = bit
      rw [append_values]
      exact Fin.snoc_last _ _
  | input i => exact ⟨Emission.from_wire_keeps _ _, rfl⟩
  | neg p ih =>
    obtain ⟨hkeep, he⟩ := ih b read
    refine ⟨Emission.append_keeps hkeep _, ?_⟩
    rw [emitFormula, Emission.append_result]
    simp only [Gate.formula, UnboundedFormula.eval_neg, BoolFormula.eval]
    change Bool.not (Emission.resultValue (emitFormula b read p) input) = _
    rw [he]
  | conj p q ihp ihq | disj p q ihp ihq | xor p q ihp ihq =>
    dsimp only [emitFormula, BoolFormula.eval]
    let a := emitFormula b read p
    let r (i : Fin k) := a.readWire (read i)
    let e := emitFormula a.built r q
    obtain ⟨ha, hva⟩ := ihp b read
    obtain ⟨he, hve⟩ := ihq a.built r
    have hij : (fun i => a.built.values input (r i)) = fun i => b.values input (read i) :=
      funext (fun i => ha (read i))
    rw [hij] at hve
    refine ⟨Emission.binary_keeps ha he _, ?_⟩
    rw [Emission.binary_result he, hva, hve]
    intro m i j v
    simp [Gate.formula]

private theorem lower_prefix_values {n : Nat} (C : BooleanCircuit n) (input : Fin n → Bool)
    (k : Nat) (hk : k ≤ C.gateCount) :
    let e := lowerPrefix C k hk
    ∀ wire, e.built.values input (e.wire wire) = C.values input k hk wire := by
  induction k with
  | zero => dsimp only; intro _; rfl
  | succ k ih =>
    let previous := lowerPrefix C k (Nat.le_of_succ_le hk)
    let p := C.gate ⟨k, hk⟩
    let e := emitFormula previous.built previous.wire p.lower
    obtain ⟨he, hr⟩ := emit_formula_correct p.lower previous.built previous.wire input
    have hread : (fun i => previous.built.values input (previous.wire i)) = C.values input k (Nat.le_of_succ_le hk) :=
      funext (ih (Nat.le_of_succ_le hk))
    dsimp only
    intro wire
    change e.built.values input (Fin.snoc (α := fun _ => Fin (n + e.built.count))
      (fun i => e.readWire (previous.wire i)) e.result wire) = _
    rw [BooleanCircuit.values]
    refine Fin.lastCases ?_ (fun i => ?_) wire
    · change e.built.values input (Fin.snoc (n := n.add k) (α := fun _ => Fin (n + e.built.count))
        (fun i => e.readWire (previous.wire i)) e.result (Fin.last (n.add k))) = _
      simp only [Fin.snoc_last]
      have hvalue : e.built.values input e.result = p.lower.eval (fun i => previous.built.values input (previous.wire i)) := hr
      rw [hvalue, hread]
      rfl
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, he]
      exact congrFun hread i

private theorem builder_to_circuit_values {n : Nat} (b : Builder n) (output : Fin (n + b.count)) (input : Fin n → Bool)
    (k : Nat) (hk : k ≤ b.count) :
    (GateCircuit.toCircuit ⟨b.count, b.gate, output⟩).values input k hk = b.prefixValues input k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [BooleanCircuit.values, Builder.prefixValues]
    rw [ih]
    rfl

/-- Bounded fan-in lowering preserves the output for every assignment to
the original input wires. Lowering introduces only deterministic gates. -/
theorem lower_circuit_eval {n : Nat} (C : BooleanCircuit n) (input : Fin n → Bool) :
    (lowerCircuit C).toCircuit.eval input = C.eval input := by
  let e := lowerPrefix C C.gateCount le_rfl
  change (GateCircuit.toCircuit ⟨e.built.count, e.built.gate, e.wire C.output⟩).values input e.built.count le_rfl
    (e.wire C.output) = _
  rw [builder_to_circuit_values]
  exact lower_prefix_values C input C.gateCount le_rfl C.output

private theorem emit_formula_count {n k : Nat} (p : BoolFormula (Fin k)) (b : Builder n)
    (read : Fin k → Fin (n + b.count)) : (emitFormula b read p).built.count ≤ b.count + p.size := by
  induction p generalizing b with
  | literal bit => simp [emitFormula, Builder.appendGate, BoolFormula.size]
  | input i => simp [emitFormula, Emission.fromWire, BoolFormula.size]
  | neg p ih =>
    have hp := ih b read
    simp only [emitFormula, Emission.append, Builder.appendGate, BoolFormula.size]
    omega
  | conj p q ihp ihq | disj p q ihp ihq | xor p q ihp ihq =>
    let a := emitFormula b read p
    let r (i : Fin k) := a.readWire (read i)
    let next := emitFormula a.built r q
    have hp : a.built.count ≤ b.count + p.size := ihp b read
    have hq : next.built.count ≤ a.built.count + q.size := ihq a.built r
    change next.built.count + 1 ≤ b.count + (1 + p.size + q.size)
    omega

private def prefixNodes {n : Nat} (C : BooleanCircuit n) (k : Nat) (hk : k ≤ C.gateCount) : Nat :=
  ((List.finRange k).map fun i => (C.gate (i.castLE hk)).size).sum

private theorem prefix_nodes_succ {n : Nat} (C : BooleanCircuit n) (k : Nat) (hk : k + 1 ≤ C.gateCount) :
    prefixNodes C (k + 1) hk = prefixNodes C k (Nat.le_of_succ_le hk) + (C.gate ⟨k, hk⟩).size := by
  rw [prefixNodes, List.finRange_succ_last, List.map_append, List.sum_append, List.map_map, List.map_singleton,
    List.sum_singleton, prefixNodes]
  rfl

private theorem lower_prefix_count {n : Nat} (C : BooleanCircuit n) (k : Nat) (hk : k ≤ C.gateCount) :
    (lowerPrefix C k hk).built.count ≤ 3 * prefixNodes C k hk := by
  induction k with
  | zero => simp [lowerPrefix, Builder.empty, prefixNodes]
  | succ k ih =>
    let previous := lowerPrefix C k (Nat.le_of_succ_le hk)
    let p := C.gate ⟨k, hk⟩
    have hp := emit_formula_count p.lower previous.built previous.wire
    have hb := UnboundedFormula.lower_size p
    have hprev : previous.built.count ≤ 3 * prefixNodes C k (Nat.le_of_succ_le hk) := ih _
    rw [prefix_nodes_succ, Nat.mul_add]
    change (emitFormula previous.built previous.wire p.lower).built.count ≤ 3 * prefixNodes C k _ + 3 * p.size
    omega

/-- The lowered circuit has at most a constant factor more gates than the
original formula-node count. -/
theorem lower_circuit_gate_count {n : Nat} (C : BooleanCircuit n) :
    (lowerCircuit C).gateCount ≤ 3 * C.formulaNodes := by
  simpa [lowerCircuit, prefixNodes, BooleanCircuit.formulaNodes] using lower_prefix_count C C.gateCount le_rfl

/-- Counting satisfying assignments to the original inputs commutes
exactly with the lowering. -/
theorem lower_circuit_accepting_count {n : Nat} (C : BooleanCircuit n) :
    (∑ v : Fin n → Bool, indicator ((lowerCircuit C).toCircuit.eval v = true) 1) =
      ∑ v : Fin n → Bool, indicator (C.eval v = true) 1 := by
  simp_rw [lower_circuit_eval]

end NPOracle.LocalArithmetization.BoundedFanInCompiler
