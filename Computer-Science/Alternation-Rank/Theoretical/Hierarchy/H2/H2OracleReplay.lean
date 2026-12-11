import Theoretical.Hierarchy.H2.H2OracleInstruction

namespace NPOracle.H2Closure.FiniteReplay

open Turing BitOracleTime BitOracleReplay Exposure

/-- A finite code records just what a replay can observe. -/
structure Description where
  start : Nat
  initialCell : Nat
  zero : Nat
  one : Nat
  question : Nat × Nat
  result : Nat × Nat
  rows : List ((Nat × Bool) × Op)
  deriving Encodable

noncomputable section

open scoped Classical in
def action (p : Description) (i : Nat × Bool) : Op :=
  if h : ∃ op, (i,op) ∈ p.rows then h.choose else .finish i.1

def start (p : Description) (w : Word) : State :=
  (p.start, Function.update (fun _ => []) p.initialCell (w.map fun b => if b then p.one else p.zero))

def step (p : Description) (z : State) (b : Bool) := execute (action p (z.1,b)) z.2

def observe (tag : Nat × Nat) (z : State) : Word := (z.2 tag.1).map fun v => decide (v = tag.2)

abbrev Behaviour := Word → Word → Word × Word

def run (p : Description) : Behaviour := fun w bs =>
  let z := bs.foldl (step p) (start p w)
  (observe p.question z, observe p.result z)

variable (M : Machine)

def behaviour : Behaviour := fun w bs =>
  let z := replay M w bs
  (query M z, (z.stk M.base.k₁).map M.outputAlphabet)

local instance finiteStacks : Fintype M.base.K := M.base.kFin
local instance labels : Fintype M.base.Λ := M.base.ΛFin
local instance registers : Fintype M.base.σ := M.base.σFin

abbrev Naming (M : Machine) := Names M.base.Γ M.base.Λ M.base.σ

private def marks {K : Type} [DecidableEq K] {Γ : K → Type} (k : K) (e : Γ k ≃ Bool) :
    Support Γ := by
  classical
  exact fun j => if h : k = j then h ▸ Finset.univ.image e.symm else ∅

private theorem marked {K : Type} [DecidableEq K] {Γ : K → Type} (k : K)
    (e : Γ k ≃ Bool) (u : Γ k) : u ∈ marks k e k := by
  classical
  simp only [marks, dite_true]
  exact Finset.mem_image.mpr ⟨e u, Finset.mem_univ _, e.symm_apply_apply u⟩

private theorem supply : ∃ N : Naming M,
    (∀ l b k, symbols (instruction M l b) k ⊆ N.limit k) ∧
    (∀ x, x ∈ N.limit M.base.k₀) ∧ (∀ x, x ∈ N.limit M.base.k₁) ∧
    (∀ x, x ∈ N.limit M.queryStack) := by
  classical
  let B := fun k => Finset.univ.biUnion fun z : M.base.Λ × Bool =>
    symbols (instruction M z.1 z.2) k
  let X := marks M.base.k₀ M.inputAlphabet
  let Y := marks M.base.k₁ M.outputAlphabet
  let Z := marks M.queryStack M.queryAlphabet
  obtain ⟨N, h⟩ := names (Λ := M.base.Λ) (σ := M.base.σ)
    (fun k => B k ∪ (X k ∪ (Y k ∪ Z k)))
  refine ⟨N, ?_⟩
  rw [h]
  refine ⟨fun l b k x hx => Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨(l,b), Finset.mem_univ _, hx⟩), ?_, ?_, ?_⟩
  · exact fun x => Finset.mem_union_right _ (Finset.mem_union_left _ (marked _ _ x))
  · exact fun x => Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_left _ (marked _ _ x)))
  · exact fun x => Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (marked _ _ x)))

private abbrev Idx (M : Machine) := (Option M.base.Λ × M.base.σ) × Bool

variable (N : Naming M)

private def idx (z : Idx M) := (N.state z.1, z.2)

private theorem compile (fits : ∀ l b k, symbols (instruction M l b) k ⊆ N.limit k) :
    ∃ ops : Idx M → Op, ∀ (c : M.base.Cfg) (z : State) (b : Bool),
      relates N c z → relates N (advance M c b)
        (execute (ops ((c.l,c.var),b)) z.2) := by
  choose f hf using fun l b v => instruction_code N (instruction M l b) (fits l b) v
  let ops : Idx M → Op := fun
    | ((none,v),_) => .finish (N.state (none,v))
    | ((some l,v),b) => f l b v
  refine ⟨ops, ?_⟩
  rintro ⟨l,v,u⟩ z b ⟨_,h,e⟩
  cases l with
  | none => exact ⟨rfl,h,e⟩
  | some l => exact hf l b v u z.2 h e

private def tag (k : M.base.K) (e : M.base.Γ k ≃ Bool) := (N.cell k, N.digit k (e.symm true))

private def desc (ops : Idx M → Op) : Description where
  start := N.state (some M.base.main, M.base.initialState)
  initialCell := N.cell M.base.k₀
  zero := N.digit M.base.k₀ (M.inputAlphabet.symm false)
  one := N.digit M.base.k₀ (M.inputAlphabet.symm true)
  question := tag M N M.queryStack M.queryAlphabet
  result := tag M N M.base.k₁ M.outputAlphabet
  rows := Finset.univ.toList.map fun i => (idx M N i, ops i)

variable (ops : Idx M → Op)

private theorem fetch (i : Idx M) :
    action (desc M N ops) (idx M N i) = ops i := by
  have h : ∃ op, (idx M N i,op) ∈ (desc M N ops).rows :=
    ⟨ops i, List.mem_map.mpr ⟨i, by simp, rfl⟩⟩
  rw [action, dite_eq_left h]
  obtain ⟨j, _, e⟩ := List.mem_map.mp h.choose_spec
  obtain ⟨p,q⟩ := Prod.mk.inj e
  have eq : j = i := Prod.ext (N.faithful (congrArg Prod.fst p)) (Prod.mk.inj p).2
  exact q.symm.trans (congrArg ops eq)

private theorem initial_ok (x : Word) (ok : ∀ v, v ∈ N.limit M.base.k₀) :
    relates N (initial M x) (start (desc M N ops) x) := by
  refine ⟨rfl,?_,?_⟩
  · intro k
    by_cases h : k = M.base.k₀
    · subst k
      exact fun v _ => ok v
    simp [initial, initList, h]
  intro k
  by_cases h : k = M.base.k₀
  · subst k
    simp only [start, desc, Function.update_self, initial, initList, dite_true, eq_mpr_eq_cast, cast_eq, List.map_map]
    apply List.map_congr_left
    intro b _
    cases b <;> rfl
  simp only [start, desc, Function.update_of_ne (N.inj.ne h), initial, initList,
    dite_eq_right h, List.map_nil]

private theorem read_ok (k : M.base.K) (e : M.base.Γ k ≃ Bool)
    (ok : ∀ v, v ∈ N.limit k) {c : M.base.Cfg} {z : State} (h : relates N c z) :
    observe (tag M N k e) z = (c.stk k).map e := by
  simp only [observe, tag, h.2.2 k, List.map_map]
  apply List.map_congr_left
  intro v _
  apply Bool.eq_iff_iff.mpr
  change decide (N.digit k v = N.digit k (e.symm true)) = true ↔ e v = true
  rw [decide_eq_true_iff]
  exact ⟨fun eq => e.eq_symm_apply.mp (N.unique k (ok v) (ok _) eq),
    fun eq => congrArg (N.digit k) (e.eq_symm_apply.mpr eq)⟩

theorem represent : ∃ p, run p = behaviour M := by
  obtain ⟨N, fits, hx, hy, hq⟩ := supply M
  obtain ⟨ops, sim⟩ := compile M N fits
  let p := desc M N ops
  have follows (c : M.base.Cfg) (z : State) (h : relates N c z) (bs : Word) :
      relates N (bs.foldl (advance M) c) (bs.foldl (step p) z) := by
    induction bs generalizing c z with
    | nil => exact h
    | cons b bs ih =>
      apply ih
      change relates N (advance M c b) (execute (action (desc M N ops) (z.1,b)) z.2)
      rw [← h.1, show (N.state (c.l,c.var),b) = idx M N ((c.l,c.var),b) from rfl, fetch]
      exact sim c z b h
  refine ⟨p, funext fun x => funext fun bs => ?_⟩
  have h := follows _ _ (initial_ok M N ops x hx) bs
  exact Prod.ext (read_ok M N _ _ hq h) (read_ok M N _ _ hy h)

theorem countable : (Set.range behaviour).Countable := by
  apply (Set.countable_range run).mono
  rintro _ ⟨M,rfl⟩
  exact represent M

end
end NPOracle.H2Closure.FiniteReplay
