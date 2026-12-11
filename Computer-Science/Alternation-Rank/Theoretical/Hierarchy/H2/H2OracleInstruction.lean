import Theoretical.Hierarchy.H2.H2OracleAssignment
import Theoretical.Machines.BitOracle.BitOracleReplay
import Mathlib.Tactic.DeriveEncodable

/-! Finite descriptions of the observable behaviour of BitOracleTime.Machine.
We use only symbols initially present or pushed by some instruction.
The internal stack alphabets in FinTM2 need not themselves be finite. -/

namespace NPOracle.H2Closure.FiniteReplay

open Turing BitOracleTime BitOracleReplay Exposure

inductive Op where
  | finish (state : Nat)
  | push (k v : Nat) (next : Op)
  | pop (k : Nat) (next : Op)
  | test (k : Nat) (v : Option Nat) (yes no : Op)
  deriving Encodable

abbrev Store := Nat → List Nat
abbrev State := Nat × Store

def execute : Op → Store → State
  | .finish u, s => (u,s)
  | .push k v t, s => execute t (Function.update s k (v :: s k))
  | .pop k t, s => execute t (Function.update s k (s k).tail)
  | .test k v t e, s => if (s k).head? = v then execute t s else execute e s

noncomputable section

variable {K Λ σ : Type} {Γ : K → Type}

abbrev Support (Γ : K → Type) := ∀ k, Finset (Γ k)
abbrev Tapes (Γ : K → Type) := ∀ k, List (Γ k)

/-- Finite tables use natural-number names for the relevant symbols. -/
structure Names (Γ : K → Type) (Λ σ : Type) where
  cell : K → Nat
  inj : Function.Injective cell
  limit : Support Γ
  digit : ∀ k, Γ k → Nat
  unique : ∀ k, Set.InjOn (digit k) ↑(limit k)
  state : Option Λ × σ → Nat
  faithful : Function.Injective state

variable (N : Names Γ Λ σ)

def valid (u : Tapes Γ) := ∀ k, ∀ x ∈ u k, x ∈ N.limit k
def agrees (u : Tapes Γ) (s : Store) := ∀ k, s (N.cell k) = (u k).map (N.digit k)

def relates (c : TM2.Cfg Γ Λ σ) (z : State) :=
  N.state (c.l, c.var) = z.1 ∧ valid N c.stk ∧ agrees N c.stk z.2

private theorem number {α : Type} (s : Finset α) :
    ∃ f : α → Nat, Set.InjOn f (↑s : Set α) := by
  classical
  refine ⟨fun a => if h : a ∈ s then ((Fintype.equivFin s) ⟨a,h⟩).val else 0, ?_⟩
  intro a ha b hb e
  simp only [dite_eq_left (show a ∈ s from ha), dite_eq_left (show b ∈ s from hb)] at e
  exact congrArg Subtype.val ((Fintype.equivFin s).injective (Fin.ext e))

theorem names [Fintype K] [Fintype Λ] [Fintype σ] (limit : Support Γ) :
    ∃ N : Names Γ Λ σ, N.limit = limit := by
  classical
  choose digit unique using fun k => number (limit k)
  exact ⟨⟨fun k => ((Fintype.equivFin K) k).val, fun _ _ h =>
    (Fintype.equivFin K).injective (Fin.ext h), limit, digit, unique,
    fun x => ((Fintype.equivFin (Option Λ × σ)) x).val, fun _ _ h =>
      (Fintype.equivFin _).injective (Fin.ext h)⟩,rfl⟩

variable [DecidableEq K]

private theorem replace {u : Tapes Γ} {s : Store} (h : agrees N u s)
    (k : K) (t : List (Γ k)) :
    agrees N (Function.update u k t) (Function.update s (N.cell k) (t.map (N.digit k))) := by
  intro j
  by_cases eq : j = k
  · subst j
    simp
  simp [Function.update_of_ne eq, Function.update_of_ne (N.inj.ne eq), h j]

private theorem replace_valid {u : Tapes Γ} (h : valid N u)
    (k : K) (t : List (Γ k)) (ok : ∀ v ∈ t, v ∈ N.limit k) :
    valid N (Function.update u k t) := by
  intro j
  by_cases eq : j = k
  · subst j; simpa
  rw [Function.update_of_ne eq]
  exact h j

omit [DecidableEq K] in
private theorem dispatch (k : K) (f : Option (Γ k) → Op) :
    ∃ t : Op, ∀ (u : Tapes Γ) (s : Store), valid N u → agrees N u s →
      execute t s = execute (f (u k).head?) s := by
  classical
  let build := fun l : List (Γ k) =>
    l.foldr (fun a t => Op.test (N.cell k) (some (N.digit k a)) (f (some a)) t) (f none)
  refine ⟨build (N.limit k).toList, fun u s ok h => ?_⟩
  have all (l : List (Γ k)) (subset : ∀ a ∈ l, a ∈ N.limit k)
      (incl : ∀ a, (u k).head? = some a → a ∈ l) :
      execute (build l) s = execute (f (u k).head?) s := by
    induction l with
    | nil =>
      cases e : (u k).head? with
      | none => rfl
      | some a => exact (List.not_mem_nil (incl a e)).elim
    | cons a l ih =>
      change execute (.test _ _ _ (build l)) s = _
      rw [execute, h k, List.head?_map]
      split
      next eq =>
        obtain ⟨b, eb, equal⟩ := Option.map_eq_some_iff.mp eq
        have same := N.unique k (subset b (incl b eb)) (subset a (by simp)) equal
        rw [eb, same]
      next ne =>
        apply ih (fun b hb => subset b (by simp [hb]))
        intro b eb
        exact (List.mem_cons.mp (incl b eb)).resolve_left fun e => ne (by rw [eb, e]; rfl)
  exact all _ (by simp) fun a ha => Finset.mem_toList.mpr (ok k a (List.mem_of_mem_head? ha))

variable [Fintype σ]

open scoped Classical in
def symbols : TM2.Stmt Γ Λ σ → Support Γ
  | .push k f t => fun j => symbols t j ∪
      if h : k = j then h ▸ Finset.univ.image f else ∅
  | .peek _ _ t | .pop _ _ t | .load _ t => symbols t
  | .branch _ l r => fun k => symbols l k ∪ symbols r k
  | .goto _ | .halt => fun _ => ∅

/-- Each instruction and incoming register value has a finite program. -/
theorem instruction_code (t : TM2.Stmt Γ Λ σ)
    (fits : ∀ k, symbols t k ⊆ N.limit k) (v : σ) :
    ∃ p : Op, ∀ (u : Tapes Γ) (s : Store), valid N u → agrees N u s →
      relates N (TM2.stepAux t v u) (execute p s) := by
  classical
  induction t generalizing v with
  | halt => exact ⟨.finish (N.state (none,v)), fun _ _ h e => ⟨rfl,h,e⟩⟩
  | goto f => exact ⟨.finish (N.state (some (f v),v)), fun _ _ h e => ⟨rfl,h,e⟩⟩
  | load f t ih => exact ih fits (f v)
  | branch f l r ih jh =>
    have left (k) : symbols l k ⊆ N.limit k := fun _ ha =>
      fits k (by rw [symbols]; exact Finset.mem_union_left _ ha)
    have right (k) : symbols r k ⊆ N.limit k := fun _ ha =>
      fits k (by rw [symbols]; exact Finset.mem_union_right _ ha)
    cases e : f v
    · simpa only [TM2.stepAux, e, Bool.cond_false] using jh right v
    · simpa only [TM2.stepAux, e, Bool.cond_true] using ih left v
  | push k f t ih =>
    have next (j) : symbols t j ⊆ N.limit j := fun _ ha =>
      fits j (by simp only [symbols]; exact Finset.mem_union_left _ ha)
    have mem : f v ∈ N.limit k := fits k (by
      simp only [symbols, dite_true]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩))
    obtain ⟨p, good⟩ := ih next v
    refine ⟨.push (N.cell k) (N.digit k (f v)) p, fun u s h e => ?_⟩
    rw [TM2.stepAux, execute, e k]
    refine good _ _ (replace_valid N h k _ ?_) (replace N e k (f v :: u k))
    intro a ha
    rcases List.mem_cons.mp ha with eq | old
    · exact eq.symm ▸ mem
    exact h k a old
  | peek k f t ih =>
    choose p good using fun a => ih fits (f v a)
    obtain ⟨q, spec⟩ := dispatch N k p
    refine ⟨q, fun u s h e => ?_⟩
    rw [TM2.stepAux, spec u s h e]
    exact good _ _ _ h e
  | pop k f t ih =>
    choose p good using fun a => ih fits (f v a)
    obtain ⟨q, spec⟩ := dispatch N k (fun a => .pop (N.cell k) (p a))
    refine ⟨q, fun u s h e => ?_⟩
    rw [TM2.stepAux, spec u s h e, execute, e k, ← List.map_tail]
    exact good _ _ _ (replace_valid N h k _ (fun a ha => h k a (List.mem_of_mem_tail ha)))
      (replace N e k (u k).tail)

end
end NPOracle.H2Closure.FiniteReplay
