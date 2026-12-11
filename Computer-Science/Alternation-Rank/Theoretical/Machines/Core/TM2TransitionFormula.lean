import Theoretical.Machines.Core.TM2TransitionFormulaModel
import Theoretical.Machines.Circuits.UnboundedFormula

namespace NPOracle.BoundedTM2

open Turing

variable {K Λ σ V : Type} {Γ : K → Type} {cap : Nat}

theorem table_any_spec {A : Type} [Enumeration A] (term : A → UnboundedFormula V) (input : V → Bool) :
    (tableAny term).eval input = true ↔ ∃ a, (term a).eval input = true := by
  rw [tableAny, UnboundedFormula.eval_any]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨_, hi⟩
  · rintro ⟨a, ha⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Enumeration.complete a)
    exact ⟨⟨i, hi⟩, ha⟩

theorem select_table_eval {A : Type} [Enumeration A] [DecidableEq A] {enabled : A → UnboundedFormula V}
    {input : V → Bool} {value : A} (h : OneHot enabled input value) (term : A → UnboundedFormula V) :
    (selectTable enabled term).eval input = (term value).eval input := by
  apply Bool.eq_iff_iff.mpr
  rw [selectTable, table_any_spec]
  unfold OneHot at h
  simp only [UnboundedFormula.eval_both, h, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, rfl, ha⟩
    exact ha
  · exact fun ha => ⟨value, rfl, ha⟩

theorem map_table_rep {A B : Type} [Enumeration A] [DecidableEq A] [DecidableEq B] {enabled : A → UnboundedFormula V}
    {input : V → Bool} {value : A} (h : OneHot enabled input value) (f : A → B) :
    OneHot (mapTable f enabled) input (f value) :=
  fun target => select_table_eval h (fun a => .literal (decide (f a = target)))

variable [DecidableEq K] [Enumeration σ] [DecidableEq σ] [DecidableEq Λ]
  [∀ k, Enumeration (Γ k)] [∀ k, DecidableEq (Γ k)]

omit [∀ k, Enumeration (Γ k)] in
private theorem replace_cell {s : StackFormula Γ cap V} {values : (k : K) → Tape (Γ k) cap} {input : V → Bool}
    (hs : CellsRepresent s input values) {k : K} {form : Fin cap → Option (Γ k) → UnboundedFormula V}
    {tape : Tape (Γ k) cap} (h : ∀ i, OneHot (form i) input (tape i)) :
    CellsRepresent (Function.update s k form) input (Function.update values k tape) := by
  intro j i
  by_cases he : j = k
  · subst j
    simpa using h i
  · simpa [Function.update_of_ne he] using hs j i

private theorem head_cell_rep {A : Type} [DecidableEq A] {s : Fin cap → Option A → UnboundedFormula V}
    {tape : Tape A cap} {input : V → Bool} (hs : ∀ i, OneHot (s i) input (tape i)) :
    OneHot (headFormula s) input (headCell tape) := by
  intro a
  by_cases h : 0 < cap
  · simpa only [headFormula, headCell, dite_eq_left h] using hs ⟨0, h⟩ a
  · simp only [headFormula, headCell, dite_eq_right h, UnboundedFormula.eval_literal]

private theorem push_cell_rep {A : Type} [DecidableEq A] {s : Fin cap → Option A → UnboundedFormula V}
    {tape : Tape A cap} {input : V → Bool} (hs : ∀ i, OneHot (s i) input (tape i))
    {sym : Option A → UnboundedFormula V} {a : A} (ha : OneHot sym input (some a)) :
    ∀ i, OneHot (pushFormula sym s i) input (pushCell a tape i) := by
  intro i v
  by_cases h : i.val = 0
  · simpa only [pushFormula, pushCell, ite_eq_left h] using ha v
  · simpa only [pushFormula, pushCell, ite_eq_right h] using hs ⟨i.val - 1, Nat.sub_le .. |>.trans_lt i.isLt⟩ v

private theorem pop_cell_rep {A : Type} [DecidableEq A] {s : Fin cap → Option A → UnboundedFormula V}
    {tape : Tape A cap} {input : V → Bool} (hs : ∀ i, OneHot (s i) input (tape i)) :
    ∀ i, OneHot (popFormula s i) input (popCell tape i) := by
  intro i v
  by_cases h : i.val + 1 < cap
  · simpa only [popFormula, popCell, dite_eq_left h] using hs ⟨i.val + 1, h⟩ v
  · simp only [popFormula, popCell, dite_eq_right h, UnboundedFormula.eval_literal]

private theorem read_register_rep {A : Type} [Enumeration A] [DecidableEq A]
    (f : σ → Option A → σ) {r : σ → UnboundedFormula V} {s : Fin cap → Option A → UnboundedFormula V}
    {value : σ} {tape : Tape A cap} {input : V → Bool} (hr : OneHot r input value)
    (hs : ∀ i, OneHot (s i) input (tape i)) :
    OneHot (readRegisterFormula f r s) input (f value (headCell tape)) := by
  have hprod : OneHot (fun p : σ × Option A => (r p.1).both (headFormula s p.2)) input (value, headCell tape) := by
    intro p
    rw [UnboundedFormula.eval_both, hr, head_cell_rep hs]
    apply Bool.eq_iff_iff.mpr
    cases p
    simp
  exact map_table_rep hprod (fun p => f p.1 p.2)

/-- Executing the transition circuit on a one-hot configuration simulates
the bounded TM₂ statement, including adaptive choices between branches. -/
theorem compile_statement_correct (code : TM2.Stmt Γ Λ σ) {form : σ → UnboundedFormula V}
    {cells : StackFormula Γ cap V} {r : σ} {s : (k : K) → Tape (Γ k) cap} {input : V → Bool}
    (hr : OneHot form input r) (hs : CellsRepresent cells input s) :
    (compileStatement code form cells).Represents input (executeStatement code r s) := by
  induction code generalizing form cells r s with
  | push k f next ih =>
    exact ih hr (replace_cell hs (push_cell_rep (hs k) (map_table_rep hr (some ∘ f))))
  | peek k f next ih => exact ih (read_register_rep f hr (hs k)) hs
  | pop k f next ih => exact ih (read_register_rep f hr (hs k)) (replace_cell hs (pop_cell_rep (hs k)))
  | load f next ih => exact ih (map_table_rep hr f) hs
  | branch f yes no ihYes ihNo =>
    have test := map_table_rep hr f true
    cases h : f r with
    | false =>
      obtain ⟨hl, hv, hb⟩ := ihNo hr hs
      have ht : (mapTable f form true).eval input = false := by simpa [h] using test
      constructor
      · intro l
        simpa [compileStatement, chooseFormula, ht, executeStatement, h] using hl l
      · constructor
        · intro v
          simpa [compileStatement, chooseFormula, ht, executeStatement, h] using hv v
        · intro k i v
          simpa [compileStatement, chooseFormula, ht, executeStatement, h] using hb k i v
    | true =>
      obtain ⟨hl, hv, hb⟩ := ihYes hr hs
      have ht : (mapTable f form true).eval input = true := by simpa [h] using test
      constructor
      · intro l
        simpa [compileStatement, chooseFormula, ht, executeStatement, h] using hl l
      · constructor
        · intro v
          simpa [compileStatement, chooseFormula, ht, executeStatement, h] using hv v
        · intro k i v
          simpa [compileStatement, chooseFormula, ht, executeStatement, h] using hb k i v
  | goto f => exact ⟨map_table_rep hr (some ∘ f), hr, hs⟩
  | halt => exact ⟨fun _ => rfl, hr, hs⟩

theorem compile_step_correct [Enumeration Λ] (code : Λ → TM2.Stmt Γ Λ σ)
    {form : ConfigurationFormula Γ Λ σ cap V} {state : Configuration Γ Λ σ cap} {input : V → Bool}
    (h : form.Represents input state) : (compileStep code form).Represents input (stepCells code state) := by
  let output (label : Option Λ) := match label with
    | none => form
    | some l => compileStatement (code l) form.register form.cells
  have hcase : (output state.label).Represents input (stepCells code state) := by
    cases hl : state.label with
    | none => simpa [output, stepCells, hl] using h
    | some l => simpa [output, stepCells, hl] using compile_statement_correct (code l) h.2.1 h.2.2
  obtain ⟨hl, hr, hs⟩ := hcase
  refine ⟨fun l => ?_, fun r => ?_, fun k i v => ?_⟩
  · exact (select_table_eval h.1 (fun choice => (output choice).label l)).trans (hl l)
  · exact (select_table_eval h.1 (fun choice => (output choice).register r)).trans (hr r)
  · exact (select_table_eval h.1 (fun choice => (output choice).cells k i v)).trans (hs k i v)

end NPOracle.BoundedTM2
