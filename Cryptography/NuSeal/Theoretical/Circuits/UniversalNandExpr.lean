import Theoretical.Circuits.NandArithmetic
import Theoretical.Circuits.UniversalNandCode

/-!
# Formula fragments compiled compositionally into shared NAND DAGs

Negation and binary connectives compile their operands once. Sequential stages
are composed as circuits, so earlier computed wire values are never expanded
back into expression trees.
-/
namespace NuSeal.UniversalNand
open NandArithmetic

inductive Expr (n : Nat) where
  | var (i : Fin n)
  | zero
  | one
  | nand (a b : Expr n)
  | neg (a : Expr n)
  | conj (a b : Expr n)
  | disj (a b : Expr n)

def Expr.eval {n : Nat} (x : Fin n → Bool) : Expr n → Bool
  | .var i => x i
  | .zero => false
  | .one => true
  | .nand a b => !(a.eval x && b.eval x)
  | .neg a => !(a.eval x)
  | .conj a b => a.eval x && b.eval x
  | .disj a b => a.eval x || b.eval x

def Expr.cost {n : Nat} : Expr n → Nat
  | .var _ | .zero | .one => 0
  | .nand a b => a.cost + b.cost + 1
  | .neg a => a.cost + 1
  | .conj a b => a.cost + b.cost + 2
  | .disj a b => a.cost + b.cost + 3

def Expr.compile {n : Nat} (zero one : Fin n) : Expr n → Circuit n 1
  | .var i => Circuit.select (fun _ => i)
  | .zero => Circuit.select (fun _ => zero)
  | .one => Circuit.select (fun _ => one)
  | .nand a b => ((a.compile zero one).fanout (b.compile zero one)).comp Circuit.nand
  | .neg a => (a.compile zero one).comp Circuit.not
  | .conj a b => ((a.compile zero one).fanout (b.compile zero one)).comp Circuit.and
  | .disj a b => ((a.compile zero one).fanout (b.compile zero one)).comp Circuit.or

@[simp] theorem Expr.compile_gates {n : Nat} (zero one : Fin n) (e : Expr n) :
    (e.compile zero one).gates = e.cost := by
  induction e <;> simp [compile, cost, *]

theorem Expr.compile_eval {n : Nat} (zero one : Fin n) (e : Expr n)
    (x : Fin n → Bool) (hz : x zero = false) (ho : x one = true) (i : Fin 1) :
    (e.compile zero one).eval x i = e.eval x := by
  induction e generalizing i <;> simp [compile, eval, Fin.append, Fin.addCases, *]

def Expr.all {n : Nat} : List (Expr n) → Expr n
  | [] => .one
  | e :: es => .conj e (all es)

def Expr.any {n : Nat} : List (Expr n) → Expr n
  | [] => .zero
  | e :: es => .disj e (any es)

@[simp] theorem Expr.eval_all {n : Nat} (es : List (Expr n)) (x : Fin n → Bool) :
    (all es).eval x = es.all (Expr.eval x) := by
  induction es <;> simp [all, eval, *]

@[simp] theorem Expr.eval_any {n : Nat} (es : List (Expr n)) (x : Fin n → Bool) :
    (any es).eval x = es.any (Expr.eval x) := by
  induction es <;> simp [any, eval, *]

theorem Expr.cost_all_le {n : Nat} (es : List (Expr n)) (k : Nat)
    (h : ∀ e ∈ es, e.cost ≤ k) : (all es).cost ≤ es.length * (k + 2) := by
  induction es with
  | nil => simp [all, cost]
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih (fun e he => h e (by simp [he]))
    simp only [all, cost, List.length_cons]
    nlinarith

theorem Expr.cost_any_le {n : Nat} (es : List (Expr n)) (k : Nat)
    (h : ∀ e ∈ es, e.cost ≤ k) : (any es).cost ≤ es.length * (k + 3) := by
  induction es with
  | nil => simp [any, cost]
  | cons e es ih =>
    have he := h e (by simp)
    have ht := ih (fun e he => h e (by simp [he]))
    simp only [any, cost, List.length_cons]
    nlinarith

/-- Fixed-array OR-of-AND multiplexer. -/
def selectExpr {n w : Nat} (bits values : Fin w → Fin n) : Expr n :=
  Expr.any ((List.finRange w).map (fun i => .conj (.var (bits i)) (.var (values i))))

@[simp] theorem selectExpr_eval {n w : Nat} (bits values : Fin w → Fin n) (x : Fin n → Bool) :
    (selectExpr bits values).eval x = select (x ∘ bits) (x ∘ values) := by
  simp [selectExpr, select, Expr.eval, Function.comp_def]

theorem selectExpr_cost {n w : Nat} (bits values : Fin w → Fin n) :
    (selectExpr bits values).cost ≤ 5 * w := by
  have h := Expr.cost_any_le ((List.finRange w).map
    (fun i => Expr.conj (.var (bits i)) (.var (values i)))) 2 (by
      intro e he
      simp only [List.mem_map] at he
      rcases he with ⟨i, _, rfl⟩
      simp [Expr.cost])
  simpa [selectExpr, Nat.mul_comm] using h

/-- Compare a bitvector with one public one-hot index. -/
def equalIndexExpr {n w : Nat} (bits : Fin w → Fin n) (j : Fin w) : Expr n :=
  Expr.all ((List.finRange w).map (fun i => if i = j then .var (bits i) else .neg (.var (bits i))))

@[simp] theorem equalIndexExpr_eval {n w : Nat} (bits : Fin w → Fin n)
    (j : Fin w) (x : Fin n → Bool) :
    (equalIndexExpr bits j).eval x =
      (List.finRange w).all (fun i => x (bits i) == oneHot j i) := by
  simp only [equalIndexExpr, Expr.eval_all, List.all_map]
  congr 1
  funext i
  by_cases h : i = j <;> simp [h, Expr.eval, oneHot]

theorem equalIndexExpr_cost {n w : Nat} (bits : Fin w → Fin n) (j : Fin w) :
    (equalIndexExpr bits j).cost ≤ 3 * w := by
  have h := Expr.cost_all_le ((List.finRange w).map
    (fun i => if i = j then Expr.var (bits i) else .neg (.var (bits i)))) 1 (by
      intro e he
      simp only [List.mem_map] at he
      rcases he with ⟨i, _, rfl⟩
      split <;> simp [Expr.cost])
  simpa [equalIndexExpr, Nat.mul_comm] using h

/-- Validity is a polynomial scan of public possible indices. -/
def validExpr {n w : Nat} (bits : Fin w → Fin n) (limit : Nat) : Expr n :=
  Expr.any ((List.finRange w).map (fun j =>
    if j.val < limit then equalIndexExpr bits j else .zero))

@[simp] theorem validExpr_eval {n w : Nat} (bits : Fin w → Fin n)
    (limit : Nat) (x : Fin n → Bool) :
    (validExpr bits limit).eval x = selectorValid (x ∘ bits) limit := by
  simp only [validExpr, Expr.eval_any, List.any_map, selectorValid]
  congr 1
  funext j
  by_cases h : j.val < limit <;> simp [h, Expr.eval]

theorem validExpr_cost {n w : Nat} (bits : Fin w → Fin n) (limit : Nat) :
    (validExpr bits limit).cost ≤ w * (3 * w + 3) := by
  have h := Expr.cost_any_le ((List.finRange w).map (fun j =>
    if j.val < limit then equalIndexExpr bits j else Expr.zero)) (3 * w) (by
      intro e he
      simp only [List.mem_map] at he
      rcases he with ⟨i, _, rfl⟩
      split
      · exact equalIndexExpr_cost bits i
      · simp [Expr.cost])
  simpa [validExpr] using h

end NuSeal.UniversalNand
