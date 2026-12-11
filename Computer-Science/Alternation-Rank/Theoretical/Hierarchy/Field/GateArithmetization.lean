import Theoretical.Hierarchy.Field.GateArithmetizationModel
import Theoretical.Hierarchy.Field.LocalArithmetization
import Theoretical.Machines.Circuits.BooleanCircuit
import Theoretical.Machines.Circuits.UnboundedFormula

open scoped BigOperators

namespace NPOracle.LocalArithmetization

private theorem gate_constraint_arity {n : Nat} (g : Gate n) (output : Nat) :
    (g.constraint output).arity ≤ 3 := by
  cases g <;> simp [Gate.constraint, pinConstraint, unaryConstraint, binaryConstraint]

private theorem bool_list_lookup {n : Nat} (v : Fin n → Bool) (i : Fin n) :
    (List.ofFn v)[i.val]?.getD false = v i := by
  simp [i.isLt]

private theorem constraint_matches_gate {n N : Nat} (g : Gate n) (v : Fin N → Bool)
    (w : Fin N) (hn : n ≤ N) :
    let c := g.constraint w.val
    c.valid (fun j => (List.ofFn v)[c.wire j]?.getD false) = true ↔
      v w = g.formula.eval (fun j => v (j.castLE hn)) := by
  have hr (j : Fin n) : (List.ofFn v)[j.val]?.getD false = v (j.castLE hn) :=
    bool_list_lookup v (j.castLE hn)
  cases g <;> simp [Gate.constraint, Gate.formula, pinConstraint, unaryConstraint, binaryConstraint,
    -List.getElem?_ofFn, hr]

private theorem tail_count_add (cs : List Constraint) (history : List Bool) (m r : Nat) :
    acceptedTailCount cs history (m + r) =
      ∑ xs : Fin m → Bool, acceptedTailCount cs (history ++ List.ofFn xs) r := by
  induction m generalizing history with
  | zero =>
    have : Unique (Fin 0 → Bool) := ⟨⟨Fin.elim0⟩, fun _ => funext fun i => Fin.elim0 i⟩
    simp [List.ofFn_zero]
  | succ m ih =>
    rw [Nat.succ_add, acceptedTailCount, ih, ih]
    let e := Fin.consEquiv (fun _ : Fin (m + 1) => Bool)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
    change _ = (∑ xs : Fin m → Bool, acceptedTailCount cs (history ++ List.ofFn (Fin.cons true xs)) r)
      + ∑ xs : Fin m → Bool, acceptedTailCount cs (history ++ List.ofFn (Fin.cons false xs)) r
    simp [List.ofFn_succ, List.append_assoc, add_comm]

namespace GateCircuit

variable {n : Nat}

private theorem constraints_match (C : GateCircuit n) (v : Fin (n + C.gateCount) → Bool)
    (x : Fin n → Bool) (hinput : ∀ i : Fin n, v (i.castAdd C.gateCount) = x i) :
    traceAccepted C.constraints (List.ofFn v) = true ↔
      C.toCircuit.Runs x v ∧ v C.output = true := by
  simp only [traceAccepted, constraints, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, List.all_eq_true, List.mem_ofFn]
  have hgate (i : Fin C.gateCount) :
      ((C.gate i).constraint (n + i.val)).valid
        (fun j => (List.ofFn v)[((C.gate i).constraint (n + i.val)).wire j]?.getD false) = true ↔
        v (i.natAdd n) = (C.gate i).formula.eval (fun j => v (j.castLE (by omega))) :=
    constraint_matches_gate (C.gate i) v (i.natAdd n) (by have := i.isLt; omega)
  constructor
  · rintro ⟨h, hout⟩
    exact ⟨⟨hinput, fun i => (hgate i).mp (h _ ⟨i, rfl⟩)⟩, by
      simpa [pinConstraint, bool_list_lookup] using hout⟩
  · rintro ⟨hrun, hout⟩
    refine ⟨?_, by simpa [pinConstraint, bool_list_lookup] using hout⟩
    rintro _ ⟨i, rfl⟩
    exact (hgate i).mpr (hrun.2 i)

/-- Each input assignment has exactly one extension through the gate
constraints before the final output is pinned. The pin keeps precisely
that extension if the circuit accepts. -/
theorem accepted_internal_count (C : GateCircuit n) (x : Fin n → Bool) :
    acceptedTailCount C.constraints (List.ofFn x) C.gateCount = bit (C.toCircuit.eval x) := by
  classical
  let v := C.toCircuit.values x C.gateCount le_rfl
  let y₀ (j : Fin C.gateCount) := v (j.natAdd n)
  have hrun : C.toCircuit.Runs x v := C.toCircuit.values_run x
  have hv : Fin.append x y₀ = v := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · have hi : v (i.castAdd C.gateCount) = x i := hrun.1 i
      rw [Fin.append_left, hi]
    · exact Fin.append_right x y₀ j
  have htests (y : Fin C.gateCount → Bool) :
      traceAccepted C.constraints (List.ofFn x ++ List.ofFn y) = true ↔
        y = y₀ ∧ C.toCircuit.eval x = true := by
    rw [← List.ofFn_fin_append]
    rw [constraints_match C (Fin.append x y) x (Fin.append_left x y)]
    constructor
    · rintro ⟨hy, hout⟩
      have he := C.toCircuit.runs_unique x hy hrun
      refine ⟨funext fun j => (Fin.append_right x y j).symm.trans (congrFun he (j.natAdd n)), ?_⟩
      rwa [he] at hout
    · rintro ⟨rfl, hout⟩
      rw [hv]
      exact ⟨hrun, hout⟩
  have hsum := tail_count_add C.constraints (List.ofFn x) C.gateCount 0
  rw [Nat.add_zero] at hsum
  rw [hsum]
  simp only [acceptedTailCount]
  rw [Finset.sum_eq_single y₀]
  · apply congrArg (bit (R := Nat))
    exact Bool.eq_iff_iff.mpr (by simpa using htests y₀)
  · intro y _ hy
    have hn : traceAccepted C.constraints (List.ofFn x ++ List.ofFn y) = false :=
      Bool.eq_false_iff.mpr (fun h => hy ((htests y).mp h).1)
    simp [bit, hn]
  · simp

/-- Summing over free witness bits and internal wire bits preserves the
original number of accepting witnesses. -/
theorem accepted_wire_count {n w : Nat} (C : GateCircuit (n + w)) (x : Fin n → Bool) :
    acceptedTailCount C.constraints (List.ofFn x) (w + C.gateCount) =
      ∑ y : Fin w → Bool, bit (C.toCircuit.eval (Fin.append x y)) := by
  rw [tail_count_add]
  exact Finset.sum_congr rfl fun y _ => by rw [← List.ofFn_fin_append, accepted_internal_count]

theorem gate_constraint_degree_bound (C : GateCircuit n) :
    degreeBound C.constraints ≤ 3 * C.gateCount + 1 := by
  unfold degreeBound constraints
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [List.map_ofFn, List.sum_ofFn]
  apply Nat.add_le_add _ (show (pinConstraint C.output.val true).arity ≤ 1 from le_rfl)
  calc
    _ ≤ ∑ _ : Fin C.gateCount, (3 : Nat) :=
      Finset.sum_le_sum fun i _ => gate_constraint_arity (C.gate i) (n + i.val)
    _ = _ := by simp [Nat.mul_comm]

/-- Over characteristic two, the checker starts from the parity of the
original accepting witnesses, with a true degree bound proportional
to the number of bounded-fan-in gates. -/
theorem circuit_accepting_parity {F : Type} [Field F] [CharP F 2] {n w : Nat}
    (C : GateCircuit (n + w)) (x : Fin n → Bool) :
    SumCheck.partialSum (traceValue C.constraints) ((List.ofFn x).map (bit (R := F))) (w + C.gateCount) =
      bit (((∑ y : Fin w → Bool, bit (C.toCircuit.eval (Fin.append x y)) : Nat) % 2) == 1) := by
  rw [partial_sum_accepting_parity, accepted_wire_count]

end GateCircuit

end NPOracle.LocalArithmetization
