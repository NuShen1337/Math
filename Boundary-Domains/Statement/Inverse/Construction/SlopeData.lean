import Statement.Foundations.Experiments.GameData

/-! # A maximum window and a sum window on the same finite edge list

For a simple graph give the relation one orientation per undirected edge.
The maximum is zero on the empty list. Only the plateau hypothesis below
will rule that case out.
-/

noncomputable section
namespace BoundaryDomains.Plateau

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator Classical

inductive Aggregation where
  | worst
  | total
  deriving DecidableEq, Repr

variable {V : Type*} [Fintype V] {d n : ℕ}

def edges (E : V → V → Prop) : Finset (V × V) :=
  univ.filter (fun e => E e.1 e.2)

def fee (i : Aggregation) (E : V → V → Prop) : ℝ :=
  match i with
  | .worst => 1
  | .total => (edges E).card

def overlap (P : Table V d) (e : V × V) := (P e.1 * P e.2).trace.re / d

def expense (i : Aggregation) (E : V → V → Prop) (P : Table V d) : ℝ :=
  match i with
  | .worst => (insert 0 ((edges E).image (overlap P))).max' (insert_nonempty _ _)
  | .total => ∑ e ∈ edges E, overlap P e

def readings (i : Aggregation) (E : V → V → Prop) (x : ℝ) : Set ℝ :=
  {s | ∃ (d : ℕ) (_ : 0 < d) (P : Table V d), (∀ v, IsProjection (P v)) ∧
       expense i E P ≤ x ∧ score P = s}

def value (i : Aggregation) (E : V → V → Prop) (x : ℝ) := sSup (readings i E x)

def quotients (i : Aggregation) (E : V → V → Prop) (q : ℝ) : Set ℝ :=
  {r | ∃ (d : ℕ) (_ : 0 < d) (P : Table V d), (∀ v, IsProjection (P v)) ∧
       0 < expense i E P ∧ max 0 (score P-q) / expense i E P = r}

def slope (i : Aggregation) (E : V → V → Prop) (q : ℝ) := sSup (quotients i E q)

def mixture (k l : ℕ) (P : Table V d) (Q : Table V n) :
    Table V (d*(k*n)+n*(l*d)) :=
  fun v => diagonalPair (amplify (k*n) (P v),amplify (l*d) (Q v))

end BoundaryDomains.Plateau
