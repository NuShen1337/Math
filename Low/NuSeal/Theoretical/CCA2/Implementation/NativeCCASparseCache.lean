import Theoretical.CCA2.Sampling.NativeCCALazyOracle

/-! Executable sparse storage for the adaptive lazy-oracle semantics.

Only queried key/value rows are stored. The pointwise proof covers every
reserved tape, cache hit, adaptive continuation and initial table. The row
count and lookup-visit bounds do not count a full function domain. Native
bit encodings and NAND gate bounds are a further compilation step.
-/
namespace NuSeal.NativeCCA.SparseCache
open FiniteRealLaw

abbrev Table (Key Value : Type*) := List (Key × Value)
abbrev Outcome (Key Value Result : Type*) := Result × Table Key Value × Bool

variable {Key Value Result : Type*} [DecidableEq Key]

def lookup : Table Key Value → Key → Option Value
  | [], _ => none
  | (key,value)::rest, query => if query = key then some value else lookup rest query

theorem lookup_cons (table : Table Key Value) (key : Key) (value : Value) :
    lookup ((key,value)::table) = Function.update (lookup table) key (some value) := by
  funext query
  by_cases h : query = key <;> simp [lookup,Function.update,h]

def view (out : Outcome Key Value Result) : LazyOracle.Outcome Key Value Result :=
  (out.1,lookup out.2.1,out.2.2)

def mark (bad : Bool) (out : Outcome Key Value Result) : Outcome Key Value Result :=
  (out.1,out.2.1,bad || out.2.2)

def runTape (fails : Key → Value → Bool) {budget : Nat}
    (tree : LazyOracle.Tree Key Value Result budget) (table : Table Key Value)
    (tape : Fin budget → Value) : Outcome Key Value Result :=
  match tree with
  | .done result => (result,table,false)
  | .query key next =>
    match lookup table key with
    | some value => runTape fails (next value) table (fun i => tape i.succ)
    | none => mark (fails key (tape 0))
        (runTape fails (next (tape 0)) ((key,tape 0)::table) (fun i => tape i.succ))

/-- Sparse and functional caches execute the very same adaptive tree. -/
theorem runTape_refines (fails : Key → Value → Bool) {budget : Nat}
    (tree : LazyOracle.Tree Key Value Result budget) (table : Table Key Value)
    (tape : Fin budget → Value) :
    view (runTape fails tree table tape) =
      LazyOracle.runTape fails tree (lookup table) tape := by
  induction tree generalizing table with
  | done result => rfl
  | query key next ih =>
    cases hc : lookup table key with
    | some value =>
      simpa only [runTape,LazyOracle.runTape,hc] using
        ih value table (fun i => tape i.succ)
    | none =>
      simp only [runTape,LazyOracle.runTape,hc]
      change LazyOracle.mark (fails key (tape 0))
        (view (runTape fails (next (tape 0)) ((key,tape 0)::table) (fun i => tape i.succ))) = _
      rw [ih,lookup_cons]

theorem table_length_le (fails : Key → Value → Bool) {budget : Nat}
    (tree : LazyOracle.Tree Key Value Result budget) (table : Table Key Value)
    (tape : Fin budget → Value) :
    (runTape fails tree table tape).2.1.length ≤ budget + table.length := by
  induction tree generalizing table with
  | done result => simp [runTape]
  | query key next ih =>
    cases hc : lookup table key with
    | some value =>
      have h := ih value table (fun i => tape i.succ)
      simp only [runTape,hc]
      omega
    | none =>
      have h := ih (tape 0) ((key,tape 0)::table) (fun i => tape i.succ)
      simp only [runTape,hc,mark,List.length_cons] at *
      omega

def lookupVisits : Table Key Value → Key → Nat
  | [], _ => 0
  | (key,_)::rest, query => 1 + if query = key then 0 else lookupVisits rest query

theorem lookupVisits_le (table : Table Key Value) (query : Key) :
    lookupVisits table query ≤ table.length := by
  induction table with
  | nil => simp [lookupVisits]
  | cons row rest ih =>
    simp only [lookupVisits,List.length_cons]
    split <;> omega

/-- Count actual row comparisons, including the unsuccessful scan on a miss. -/
def totalVisits {budget : Nat} (tree : LazyOracle.Tree Key Value Result budget)
    (table : Table Key Value) (tape : Fin budget → Value) : Nat :=
  match tree with
  | .done _ => 0
  | .query key next =>
    lookupVisits table key + match lookup table key with
    | some value => totalVisits (next value) table (fun i => tape i.succ)
    | none => totalVisits (next (tape 0)) ((key,tape 0)::table) (fun i => tape i.succ)

theorem totalVisits_le {budget : Nat} (tree : LazyOracle.Tree Key Value Result budget)
    (table : Table Key Value) (tape : Fin budget → Value) :
    totalVisits tree table tape ≤ budget*(budget+table.length) := by
  induction tree generalizing table with
  | done result => simp [totalVisits]
  | @query n key next ih =>
    have hl := lookupVisits_le table key
    cases hc : lookup table key with
    | some value =>
      have h := ih value table (fun i => tape i.succ)
      simp only [totalVisits,hc]
      nlinarith
    | none =>
      have h := ih (tape 0) ((key,tape 0)::table) (fun i => tape i.succ)
      simp only [totalVisits,hc,List.length_cons] at *
      nlinarith

/-- Only the finite random tape is sampled. The unbounded list type does not
need an invented uniform law or an enumeration of the function domain. -/
theorem complete_output_law [Fintype Key] [Fintype Value] [Fintype Result]
    (mu : FiniteRealLaw Value) (fails : Key → Value → Bool) {budget : Nat}
    (tree : LazyOracle.Tree Key Value Result budget) (table : Table Key Value) :
    (mu.iid budget).map (fun tape => view (runTape fails tree table tape)) =
      LazyOracle.run (fun _ => mu) fails tree (lookup table) := by
  simp_rw [runTape_refines]
  exact LazyOracle.runTape_law mu fails tree (lookup table)

end NuSeal.NativeCCA.SparseCache
