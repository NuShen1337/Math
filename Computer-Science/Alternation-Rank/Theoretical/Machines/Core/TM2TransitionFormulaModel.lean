import Theoretical.Machines.Core.BoundedTM2Model
import Theoretical.Machines.Circuits.UnboundedFormulaModel

namespace NPOracle.BoundedTM2

open Turing

variable {K Λ σ V : Type} {Γ : K → Type} {cap : Nat}

class Enumeration (A : Type) where
  entries : List A
  complete : ∀ a, a ∈ entries

instance {A : Type} [Enumeration A] : Enumeration (Option A) where
  entries := none :: (Enumeration.entries (A := A)).map some
  complete a := by cases a <;> simp [Enumeration.complete]

instance {A B : Type} [Enumeration A] [Enumeration B] : Enumeration (A × B) where
  entries := (Enumeration.entries (A := A)).flatMap (fun a => (Enumeration.entries (A := B)).map fun b => (a, b))
  complete p := List.mem_flatMap.mpr ⟨p.1, Enumeration.complete _, List.mem_map.mpr ⟨p.2, Enumeration.complete _, rfl⟩⟩

def tableAny {A : Type} [Enumeration A] (term : A → UnboundedFormula V) : UnboundedFormula V :=
  let entries := Enumeration.entries (A := A)
  .any (fun i : Fin entries.length => term entries[i.val])

def selectTable {A : Type} [Enumeration A] (enabled term : A → UnboundedFormula V) : UnboundedFormula V :=
  tableAny (fun value => (enabled value).both (term value))

def mapTable {A B : Type} [Enumeration A] [DecidableEq B] (f : A → B)
    (enabled : A → UnboundedFormula V) (target : B) : UnboundedFormula V :=
  selectTable enabled (fun value => .literal (decide (f value = target)))

abbrev StackFormula (Γ : K → Type) (cap : Nat) (V : Type) :=
  (k : K) → Fin cap → Option (Γ k) → UnboundedFormula V

/-- One Boolean output per possible register, label or cell value. -/
structure ConfigurationFormula (Γ : K → Type) (Λ σ : Type) (cap : Nat) (V : Type) where
  label : Option Λ → UnboundedFormula V
  register : σ → UnboundedFormula V
  cells : StackFormula Γ cap V

def OneHot {A : Type} [DecidableEq A] (enabled : A → UnboundedFormula V) (input : V → Bool) (value : A) : Prop :=
  ∀ a, (enabled a).eval input = decide (value = a)

def CellsRepresent [∀ k, DecidableEq (Γ k)] (formula : StackFormula Γ cap V) (input : V → Bool)
    (cells : (k : K) → Tape (Γ k) cap) : Prop :=
  ∀ k i, OneHot (formula k i) input (cells k i)

def ConfigurationFormula.Represents [DecidableEq σ] [DecidableEq Λ] [∀ k, DecidableEq (Γ k)]
    (formula : ConfigurationFormula Γ Λ σ cap V) (input : V → Bool) (state : Configuration Γ Λ σ cap) : Prop :=
  OneHot formula.label input state.label ∧ OneHot formula.register input state.register ∧ CellsRepresent formula.cells input state.cells

def headFormula {A : Type} [DecidableEq A] (cells : Fin cap → Option A → UnboundedFormula V)
    (value : Option A) : UnboundedFormula V :=
  if h : 0 < cap then cells ⟨0, h⟩ value else .literal (decide ((none : Option A) = value))

def pushFormula {A : Type} (sym : Option A → UnboundedFormula V)
    (cells : Fin cap → Option A → UnboundedFormula V) (i : Fin cap) (value : Option A) : UnboundedFormula V :=
  if i.val = 0 then sym value else cells ⟨i.val - 1, Nat.sub_le .. |>.trans_lt i.isLt⟩ value

def popFormula {A : Type} [DecidableEq A] (cells : Fin cap → Option A → UnboundedFormula V)
    (i : Fin cap) (value : Option A) : UnboundedFormula V :=
  if h : i.val + 1 < cap then cells ⟨i.val + 1, h⟩ value else .literal (decide ((none : Option A) = value))

def readRegisterFormula {A : Type} [Enumeration σ] [Enumeration A] [DecidableEq σ] [DecidableEq A]
    (f : σ → Option A → σ) (r : σ → UnboundedFormula V) (cells : Fin cap → Option A → UnboundedFormula V) :
    σ → UnboundedFormula V :=
  mapTable (fun p : σ × Option A => f p.1 p.2) (fun p => (r p.1).both (headFormula cells p.2))

def chooseFormula (test : UnboundedFormula V) (yes no : ConfigurationFormula Γ Λ σ cap V) :
    ConfigurationFormula Γ Λ σ cap V :=
  ⟨fun label => test.select (yes.label label) (no.label label),
    fun r => test.select (yes.register r) (no.register r),
    fun k i b => test.select (yes.cells k i b) (no.cells k i b)⟩

variable [DecidableEq K] [Enumeration σ] [DecidableEq σ] [DecidableEq Λ]
  [∀ k, Enumeration (Γ k)] [∀ k, DecidableEq (Γ k)]

def compileStatement : TM2.Stmt Γ Λ σ → (σ → UnboundedFormula V) → StackFormula Γ cap V →
    ConfigurationFormula Γ Λ σ cap V
  | .push k f next, r, s => compileStatement next r (Function.update s k (pushFormula (mapTable (some ∘ f) r) (s k)))
  | .peek k f next, r, s => compileStatement next (readRegisterFormula f r (s k)) s
  | .pop k f next, r, s => compileStatement next (readRegisterFormula f r (s k)) (Function.update s k (popFormula (s k)))
  | .load f next, r, s => compileStatement next (mapTable f r) s
  | .branch f yes no, r, s => chooseFormula (mapTable f r true) (compileStatement yes r s) (compileStatement no r s)
  | .goto f, r, s => ⟨mapTable (some ∘ f) r, r, s⟩
  | .halt, r, s => ⟨fun label => .literal (decide ((none : Option Λ) = label)), r, s⟩

def compileStep [Enumeration Λ] (machine : Λ → TM2.Stmt Γ Λ σ) (input : ConfigurationFormula Γ Λ σ cap V) :
    ConfigurationFormula Γ Λ σ cap V :=
  let output (label : Option Λ) := match label with
    | none => input
    | some l => compileStatement (machine l) input.register input.cells
  ⟨fun l => selectTable input.label (fun choice => (output choice).label l),
    fun r => selectTable input.label (fun choice => (output choice).register r),
    fun k i v => selectTable input.label (fun choice => (output choice).cells k i v)⟩

end NPOracle.BoundedTM2
