import Theoretical.Machines.Circuits.FormulaWriter

namespace NPOracle.BitEmit

open BoundedTM2 Turing

variable {A K Λ σ : Type} {Γ : K → Type} {n cap base : A → Nat} {s : A → List Bool}
  [DecidableEq K] [Enumeration σ] [DecidableEq σ] [DecidableEq Λ]
  [∀ k, Enumeration (Γ k)] [∀ k, DecidableEq (Γ k)]
  {r : (a : A) → σ → UnboundedFormula (Fin (n a))}
  {c : (a : A) → StackFormula Γ (cap a) (Fin (n a))}

omit [DecidableEq K] in
theorem Cells.read (pos : ∀ a, 0 < cap a) (hr : Registers s base r) (hc : Cells s base c)
    (k : K) (f : σ → Option (Γ k) → σ) :
    Registers s base (fun a => readRegisterFormula f (r a) (c a k)) := by
  unfold readRegisterFormula
  apply Form.mapTable
  intro v
  apply Form.both (hr _)
  simp only [headFormula, pos, dite_true]
  exact hc k (fun a => ⟨0, pos a⟩) (Counts.constant _ 0) _

omit [DecidableEq σ] [∀ k, Enumeration (Γ k)] in
theorem Cells.push (hr : Registers s base r) (hc : Cells s base c) (k : K) (f : σ → Γ k) :
    Cells s base (fun a => Function.update (c a) k
      (pushFormula (mapTable (some ∘ f) (r a)) (c a k))) := by
  intro j i hi v
  by_cases e : j = k
  · subst j
    simp only [Function.update_self]
    let prev (a : A) : Fin (cap a) := ⟨(i a).val - 1, by have := (i a).isLt; omega⟩
    have h := Form.branch (hi.lt (Counts.constant s 1)) (Form.mapTable (some ∘ f) hr v)
      (hc k prev (hi.sub (Counts.constant s 1)) v)
    simpa only [pushFormula, decide_eq_true_eq, Nat.lt_one_iff, prev] using h
  · simp only [Function.update_of_ne e]
    exact hc j i hi v

omit [∀ k, Enumeration (Γ k)] in
theorem Cells.pop (hcap : Counts s cap) (pos : ∀ a, 0 < cap a) (hc : Cells s base c) (k : K) :
    Cells s base (fun a => Function.update (c a) k (popFormula (c a k))) := by
  intro j i hi v
  by_cases e : j = k
  · subst j
    simp only [Function.update_self]
    let next (a : A) : Fin (cap a) := ⟨((i a).val + 1) % cap a, Nat.mod_lt _ (pos a)⟩
    have hj := hi.add (Counts.constant s 1)
    have h := Form.branch (hj.lt hcap) (hc k next (hj.mod hcap) v)
      (Form.literal (decide ((none : Option (Γ k)) = v)))
    have eq (a : A) : (if decide ((i a).val+1 < cap a) then c a k (next a) v
        else .literal (decide ((none : Option (Γ k)) = v))) = popFormula (c a k) (i a) v := by
      by_cases range : (i a).val+1 < cap a
      · simp [popFormula, next, range, Nat.mod_eq_of_lt range]
      · simp [popFormula, range]
    unfold Form at h ⊢
    exact h.eq fun a => congrArg (shiftCode (base a)) (eq a)
  · simp only [Function.update_of_ne e]
    exact hc j i hi v

omit [DecidableEq K] [Enumeration σ] [DecidableEq σ] [DecidableEq Λ]
    [∀ k, Enumeration (Γ k)] [∀ k, DecidableEq (Γ k)] in
theorem StateWriter.choose {test : (a : A) → UnboundedFormula (Fin (n a))}
    {f g : (a : A) → ConfigurationFormula Γ Λ σ (cap a) (Fin (n a))}
    (ht : Form s base test) (hf : StateWriter s base f) (hg : StateWriter s base g) :
    StateWriter s base (fun a => chooseFormula (test a) (f a) (g a)) :=
  ⟨fun v => ht.select (hf.label v) (hg.label v),
    fun v => ht.select (hf.register v) (hg.register v),
    fun k i hi v => ht.select (hf.cells k i hi v) (hg.cells k i hi v)⟩

theorem StateWriter.statement (hcap : Counts s cap) (pos : ∀ a, 0 < cap a)
    (cmd : TM2.Stmt Γ Λ σ) (hr : Registers s base r) (hc : Cells s base c) :
    StateWriter s base (fun a => compileStatement cmd (r a) (c a)) := by
  induction cmd generalizing r c with
  | push k f _ ih => exact ih hr (hc.push hr k f)
  | peek k f _ ih => exact ih (hc.read pos hr k f) hc
  | pop k f _ ih => exact ih (hc.read pos hr k f) (hc.pop hcap pos k)
  | load f _ ih => exact ih (Form.mapTable f hr) hc
  | branch f _ _ iy ineg => exact choose (Form.mapTable f hr true) (iy hr hc) (ineg hr hc)
  | goto f => exact ⟨Form.mapTable (some ∘ f) hr, hr, hc⟩
  | halt => exact ⟨fun _ => Form.literal _, hr, hc⟩

theorem StateWriter.step [Enumeration Λ] (hcap : Counts s cap) (pos : ∀ a, 0 < cap a)
    (code : Λ → TM2.Stmt Γ Λ σ) {f : (a : A) → ConfigurationFormula Γ Λ σ (cap a) (Fin (n a))}
    (hf : StateWriter s base f) : StateWriter s base (fun a => compileStep code (f a)) := by
  let out (a : A) : Option Λ → ConfigurationFormula Γ Λ σ (cap a) (Fin (n a))
    | none => f a
    | some l => compileStatement (code l) (f a).register (f a).cells
  have ho (l : Option Λ) : StateWriter s base (fun a => out a l) := by
    cases l with
    | none => exact hf
    | some l => exact statement hcap pos (code l) hf.register hf.cells
  constructor
  · intro v
    dsimp only [compileStep]
    apply Form.selectTable hf.label
    intro l
    cases l with
    | none => exact hf.label v
    | some u => exact (ho (some u)).label v
  · intro v
    dsimp only [compileStep]
    apply Form.selectTable hf.label
    intro l
    cases l with
    | none => exact hf.register v
    | some u => exact (ho (some u)).register v
  · intro k i hi v
    dsimp only [compileStep]
    apply Form.selectTable hf.label
    intro l
    cases l with
    | none => exact hf.cells k i hi v
    | some u => exact (ho (some u)).cells k i hi v

end NPOracle.BitEmit
