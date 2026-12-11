import Theoretical.Circuits.KERelationCircuitMod
import Theoretical.Circuits.GarblingCircuit

/-! Actual NAND equality and newest-matching-row selection.
Only NAND DAGs and wire indices are constructed. The previous selection DAG
occurs once per stage, giving linear gate growth rather than a truth table.
This component uses explicit true/false pins; the enclosing native wrapper
must generate them, not obtain them as untrusted input promises.
-/
namespace NuSeal.NativeCCA.PriorityCircuit
open NandArithmetic
open scoped BigOperators

abbrev Bits (n : Nat) := Fin n → Bool

def pack {v : Nat} (found : Bool) (value : Bits v) : Bits (1+v) :=
  Fin.append (fun _ : Fin 1 => found) value

def selectPack {n v : Nat} (flag : Fin n) (value : Fin v → Fin n) : Circuit n (1+v) :=
  Circuit.select (Fin.addCases (fun _ : Fin 1 => flag) value)

theorem eval_selectPack {n v : Nat} (flag : Fin n) (value : Fin v → Fin n) (x : Bits n) :
    (selectPack flag value).eval x = pack (x flag) (x ∘ value) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [selectPack,pack,Function.comp_def]

def equalWords {n k : Nat} (one : Fin n) (left right : Fin k → Fin n) : Circuit n 1 :=
  Circuit.all one (fun i => GarblingCircuit.equalBit
    (Circuit.select (fun _ : Fin 1 => left i)) (Circuit.select (fun _ : Fin 1 => right i)))

theorem equalWords_true {n k : Nat} (one : Fin n) (left right : Fin k → Fin n)
    (x : Bits n) (hone : x one = true) :
    (equalWords one left right).eval x 0 = true ↔ (x ∘ left) = (x ∘ right) := by
  rw [equalWords,Circuit.eval_all one _ x hone]
  simp only [GarblingCircuit.equalBit_eval,Circuit.eval_select,Function.comp_apply]
  exact funext_iff.symm

theorem gates_equalWords {n k : Nat} (one : Fin n) (left right : Fin k → Fin n) :
    (equalWords one left right).gates = 7*k := by
  simp [equalWords]
  ring

def rowMatch {n k : Nat} (one occupied : Fin n) (query key : Fin k → Fin n) : Circuit n 1 :=
  ((Circuit.select (fun _ : Fin 1 => occupied)).fanout (equalWords one query key)).comp Circuit.and

theorem rowMatch_true {n k : Nat} (one occupied : Fin n) (query key : Fin k → Fin n)
    (x : Bits n) (hone : x one = true) :
    (rowMatch one occupied query key).eval x 0 = true ↔ x occupied = true ∧ (x ∘ query) = (x ∘ key) := by
  simp only [rowMatch,Circuit.eval_comp,Circuit.eval_and,Circuit.eval_fanout]
  change (x occupied && (equalWords one query key).eval x 0) = true ↔ _
  rw [Bool.and_eq_true,equalWords_true one query key x hone]

theorem gates_rowMatch {n k : Nat} (one occupied : Fin n) (query key : Fin k → Fin n) :
    (rowMatch one occupied query key).gates = 7*k+2 := by
  simp [rowMatch,gates_equalWords]

theorem rowMatch_eval {n k : Nat} (one occupied : Fin n) (query key : Fin k → Fin n)
    (x : Bits n) (hone : x one = true) :
    (rowMatch one occupied query key).eval x 0 =
      (x occupied && decide ((x ∘ query) = (x ∘ key))) := by
  apply Bool.eq_iff_iff.mpr
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using rowMatch_true one occupied query key x hone

def result {v : Nat} : {q : Nat} → (Fin q → Bool) → (Fin q → Bits v) → Bits v → Bits (1+v)
  | 0, _, _, fallback => pack false fallback
  | q+1, conditions, values, fallback =>
    if conditions (Fin.last q) then pack true (values (Fin.last q))
    else result (fun i => conditions i.castSucc) (fun i => values i.castSucc) fallback

def circuit {n v : Nat} (one zero : Fin n) : {q : Nat} →
    (Fin q → Circuit n 1) → (Fin q → Fin v → Fin n) → (Fin v → Fin n) → Circuit n (1+v)
  | 0, _, _, fallback => selectPack zero fallback
  | q+1, conditions, values, fallback => Circuit.muxWords (conditions (Fin.last q))
      (selectPack one (values (Fin.last q)))
      (circuit one zero (fun i => conditions i.castSucc) (fun i => values i.castSucc) fallback)

theorem circuit_eval {n v q : Nat} (one zero : Fin n) (conditions : Fin q → Circuit n 1)
    (values : Fin q → Fin v → Fin n) (fallback : Fin v → Fin n) (x : Bits n)
    (hone : x one = true) (hzero : x zero = false) :
    (circuit one zero conditions values fallback).eval x =
      result (fun i => (conditions i).eval x 0) (fun i => x ∘ values i) (x ∘ fallback) := by
  induction q with
  | zero => simp only [circuit,eval_selectPack,hzero,result]
  | succ q ih =>
    simp only [circuit,Circuit.eval_muxWords,eval_selectPack,hone,result,ih]

theorem circuit_gates {n v q : Nat} (one zero : Fin n) (conditions : Fin q → Circuit n 1)
    (values : Fin q → Fin v → Fin n) (fallback : Fin v → Fin n) :
    (circuit one zero conditions values fallback).gates =
      (∑ i, (conditions i).gates) + 8*(1+v)*q := by
  induction q with
  | zero => simp [circuit,selectPack]
  | succ q ih =>
    simp only [circuit,Circuit.gates_muxWords,selectPack,Circuit.gates_select,ih,Fin.sum_univ_castSucc]
    ring

/-- Enabled matching rows need not be unique. The largest matching index
wins even on malformed or colliding inputs, preserving table lookup order. -/
def lookup {n k v q : Nat} (one zero : Fin n) (occupied : Fin q → Fin n)
    (query : Fin k → Fin n) (keys : Fin q → Fin k → Fin n)
    (values : Fin q → Fin v → Fin n) (fallback : Fin v → Fin n) : Circuit n (1+v) :=
  circuit one zero (fun i => rowMatch one (occupied i) query (keys i)) values fallback

theorem lookup_gates {n k v q : Nat} (one zero : Fin n) (occupied : Fin q → Fin n)
    (query : Fin k → Fin n) (keys : Fin q → Fin k → Fin n)
    (values : Fin q → Fin v → Fin n) (fallback : Fin v → Fin n) :
    (lookup one zero occupied query keys values fallback).gates = q*(7*k+8*v+10) := by
  simp [lookup,circuit_gates,gates_rowMatch]
  ring

theorem lookup_eval {n k v q : Nat} (one zero : Fin n) (occupied : Fin q → Fin n)
    (query : Fin k → Fin n) (keys : Fin q → Fin k → Fin n)
    (values : Fin q → Fin v → Fin n) (fallback : Fin v → Fin n) (x : Bits n)
    (hone : x one = true) (hzero : x zero = false) :
    (lookup one zero occupied query keys values fallback).eval x =
      result (fun i => x (occupied i) && decide ((x ∘ query) = (x ∘ keys i)))
        (fun i => x ∘ values i) (x ∘ fallback) := by
  rw [lookup,circuit_eval one zero _ values fallback x hone hzero]
  simp_rw [rowMatch_eval one _ query _ x hone]

abbrev Row (k v : Nat) := Bool × Bits k × Bits v

def listLookup {k v : Nat} (query : Bits k) (fallback : Bits v) : List (Row k v) → Bits (1+v)
  | [] => pack false fallback
  | row::rest => if row.1 && decide (query = row.2.1) then pack true row.2.2 else listLookup query fallback rest

/-- Exact agreement with a newest-first list, including disabled rows and
multiple matching rows with different values. No uniqueness invariant is used. -/
theorem result_eq_listLookup {k v q : Nat} (query : Bits k) (fallback : Bits v) (rows : Fin q → Row k v) :
    result (fun i => (rows i).1 && decide (query = (rows i).2.1)) (fun i => (rows i).2.2) fallback =
      listLookup query fallback (List.ofFn rows).reverse := by
  induction q with
  | zero => simp [result,listLookup]
  | succ q ih =>
    rw [List.ofFn_succ_last,List.reverse_append]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,listLookup,result]
    rw [ih]

end NuSeal.NativeCCA.PriorityCircuit
