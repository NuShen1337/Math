import Theoretical.Machines.Core.TM2FormulaSizeModel
import Theoretical.Machines.Circuits.UnboundedFormula

namespace NPOracle.BoundedTM2

open Turing

variable {K Λ σ V : Type} {Γ : K → Type} {cap : Nat}
variable [DecidableEq K] [Enumeration σ] [DecidableEq σ] [DecidableEq Λ]
  [∀ k, Enumeration (Γ k)] [∀ k, DecidableEq (Γ k)]

private theorem both_size (x y : UnboundedFormula V) : (x.both y).size = 1 + x.size + y.size := by
  simp [UnboundedFormula.both, UnboundedFormula.size, List.finRange_succ, Nat.add_assoc]

private theorem either_size (x y : UnboundedFormula V) : (x.either y).size = 1 + x.size + y.size := by
  simp [UnboundedFormula.either, UnboundedFormula.size, List.finRange_succ, Nat.add_assoc]

private theorem select_size (x yes no : UnboundedFormula V) :
    (x.select yes no).size = 4 + 2 * x.size + yes.size + no.size := by
  simp only [UnboundedFormula.select, either_size, both_size, UnboundedFormula.size]
  omega

private theorem table_any_size {A : Type} [Enumeration A] (term : A → UnboundedFormula V) (size : Nat)
    (h : ∀ a, (term a).size ≤ size) :
    (tableAny term).size ≤ 1 + (Enumeration.entries (A := A)).length * size :=
  UnboundedFormula.size_any_le _ _ (fun _ => h _)

private theorem select_table_size {A : Type} [Enumeration A] (test term : A → UnboundedFormula V) (b c : Nat)
    (hb : ∀ a, (test a).size ≤ b) (hc : ∀ a, (term a).size ≤ c) :
    (selectTable test term).size ≤ 1 + (Enumeration.entries (A := A)).length * (1 + b + c) := by
  apply table_any_size
  intro a
  rw [both_size]
  exact Nat.add_le_add (Nat.add_le_add_left (hb a) _) (hc a)

private theorem map_table_size {A B : Type} [Enumeration A] [DecidableEq B] (f : A → B)
    (family : A → UnboundedFormula V) (size : Nat) (h : ∀ a, (family a).size ≤ size) (target : B) :
    (mapTable f family target).size ≤ imageSizeBound A size := by
  unfold mapTable imageSizeBound
  simpa only [show 1 + size + 1 = size + 2 by omega] using
    select_table_size family (fun a => .literal (decide (f a = target))) size 1 h (fun _ => le_rfl)

private theorem read_register_size {A : Type} [Enumeration A] [DecidableEq A]
    (f : σ → Option A → σ) (r : σ → UnboundedFormula V) (s : Fin cap → Option A → UnboundedFormula V)
    (size : Nat) (hb : 1 ≤ size) (hr : ∀ v, (r v).size ≤ size) (hs : ∀ i v, (s i v).size ≤ size) :
    ∀ v, (readRegisterFormula f r s v).size ≤ readSizeBound σ A size := by
  intro v
  apply map_table_size
  intro p
  rw [both_size]
  have hh : (headFormula s p.2).size ≤ size := by
    unfold headFormula
    split
    · apply hs
    · exact hb
  exact Nat.add_le_add (Nat.add_le_add_left (hr _) _) hh

omit [Enumeration σ] [DecidableEq σ] [DecidableEq Λ] [∀ k, Enumeration (Γ k)] [∀ k, DecidableEq (Γ k)] in
private theorem update_size {s : StackFormula Γ cap V} {k : K} {t : Fin cap → Option (Γ k) → UnboundedFormula V}
    {b : Nat} (hs : StackFormulaSize s b) (ht : ∀ i v, (t i v).size ≤ b) :
    StackFormulaSize (Function.update s k t) b := by
  intro j i v
  by_cases h : j = k
  · subst j
    simpa using ht i v
  · simpa [Function.update_of_ne h] using hs j i v

theorem compile_statement_size (code : TM2.Stmt Γ Λ σ) (r : σ → UnboundedFormula V) (cells : StackFormula Γ cap V)
    (b : Nat) (hb : 1 ≤ b) (hr : RegisterFormulaSize r b) (hs : StackFormulaSize cells b) :
    (compileStatement code r cells).SizeBound (statementSizeBound code b) := by
  induction code generalizing r cells b with
  | push k f next ih =>
    simp only [compileStatement, statementSizeBound]
    refine ih _ _ _ (by omega) (fun v => (hr v).trans (Nat.le_add_right _ _)) ?_
    apply update_size (fun j i v => (hs j i v).trans (Nat.le_add_right _ _))
    intro i v
    unfold pushFormula
    split
    · exact (map_table_size (some ∘ f) r b hr v).trans (Nat.le_add_left _ _)
    · exact (hs _ _ _).trans (Nat.le_add_right _ _)
  | peek k f next ih =>
    simp only [compileStatement, statementSizeBound]
    exact ih _ _ _ (by omega) (fun v => (read_register_size f r _ b hb hr (hs k) v).trans (Nat.le_add_left _ _))
      (fun j i v => (hs j i v).trans (Nat.le_add_right _ _))
  | pop k f next ih =>
    simp only [compileStatement, statementSizeBound]
    refine ih _ _ _ (by omega) (fun v => (read_register_size f r _ b hb hr (hs k) v).trans (Nat.le_add_left _ _)) ?_
    apply update_size (fun j i v => (hs j i v).trans (Nat.le_add_right _ _))
    intro i v
    unfold popFormula
    split
    · exact (hs _ _ _).trans (Nat.le_add_right _ _)
    · exact hb.trans (Nat.le_add_right _ _)
  | load f next ih =>
    simp only [compileStatement, statementSizeBound]
    exact ih _ _ _ (by omega) (fun v => (map_table_size f r b hr v).trans (Nat.le_add_left _ _))
      (fun j i v => (hs j i v).trans (Nat.le_add_right _ _))
  | branch f yes no ihYes ihNo =>
    obtain ⟨hy₁, hy₂, hy₃⟩ := ihYes r cells b hb hr hs
    obtain ⟨hn₁, hn₂, hn₃⟩ := ihNo r cells b hb hr hs
    have ht := map_table_size f r b hr true
    have combine {p q : UnboundedFormula V} (hp : p.size ≤ statementSizeBound yes b) (hq : q.size ≤ statementSizeBound no b) :
        ((mapTable f r true).select p q).size ≤ statementSizeBound (.branch f yes no) b := by
      rw [statementSizeBound, select_size]
      omega
    exact ⟨fun l => combine (hy₁ l) (hn₁ l), fun v => combine (hy₂ v) (hn₂ v), fun k i v => combine (hy₃ k i v) (hn₃ k i v)⟩
  | goto f =>
    exact ⟨fun l => (map_table_size (some ∘ f) r b hr l).trans (Nat.le_add_left _ _),
      fun v => (hr v).trans (Nat.le_add_right _ _), fun j i v => (hs j i v).trans (Nat.le_add_right _ _)⟩
  | halt => exact ⟨fun _ => hb, hr, hs⟩

private theorem le_fold_max_of_mem (entries : List Nat) (init v : Nat) (hv : v ∈ entries) :
    v ≤ entries.foldr max init := by
  induction entries with
  | nil => cases hv
  | cons h tail ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · exact le_max_left _ _
    · exact (ih hv).trans (le_max_right _ _)

/-- The size of any one compiled output formula is bounded by a machine
constant for unit-size inputs. The bound does not involve tape capacity. -/
theorem compile_step_size [Enumeration Λ] (code : Λ → TM2.Stmt Γ Λ σ)
    (form : ConfigurationFormula Γ Λ σ cap V) (b : Nat) (hb : 1 ≤ b) (h : form.SizeBound b) :
    (compileStep code form).SizeBound (stepSizeBound code b) := by
  let output (label : Option Λ) := match label with
    | none => form
    | some l => compileStatement (code l) form.register form.cells
  let cost (label : Option Λ) := (label.map fun l => statementSizeBound (code l) b).getD b
  let bound := ((Enumeration.entries (A := Option Λ)).map cost).foldr max b
  have hcost (l : Option Λ) : cost l ≤ bound :=
    le_fold_max_of_mem _ _ _ (List.mem_map.mpr ⟨l, Enumeration.complete _, rfl⟩)
  have hlocal (l : Option Λ) : (output l).SizeBound bound := by
    have hown : (output l).SizeBound (cost l) := by
      cases l with
      | none => exact h
      | some l => exact compile_statement_size (code l) _ _ b hb h.2.1 h.2.2
    exact ⟨fun i => (hown.1 i).trans (hcost l), fun i => (hown.2.1 i).trans (hcost l), fun k i v =>
      (hown.2.2 k i v).trans (hcost l)⟩
  refine ⟨fun l => ?_, fun r => ?_, fun k i v => ?_⟩
  · exact select_table_size form.label (fun c => (output c).label l) b bound h.1 (fun c => (hlocal c).1 l)
  · exact select_table_size form.label (fun c => (output c).register r) b bound h.1 (fun c => (hlocal c).2.1 r)
  · exact select_table_size form.label (fun c => (output c).cells k i v) b bound h.1 (fun c => (hlocal c).2.2 k i v)

end NPOracle.BoundedTM2
