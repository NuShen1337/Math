import Theoretical.Machines.Core.TM2TransitionFormulaModel

namespace NPOracle.BoundedTM2

open Turing

variable {K Λ σ V : Type} {Γ : K → Type} {cap : Nat}

def RegisterFormulaSize (r : σ → UnboundedFormula V) (size : Nat) : Prop := ∀ v, (r v).size ≤ size

def StackFormulaSize (s : StackFormula Γ cap V) (size : Nat) : Prop := ∀ k i v, (s k i v).size ≤ size

def ConfigurationFormula.SizeBound (form : ConfigurationFormula Γ Λ σ cap V) (size : Nat) : Prop :=
  (∀ l, (form.label l).size ≤ size) ∧ RegisterFormulaSize form.register size ∧ StackFormulaSize form.cells size

variable [Enumeration σ] [∀ k, Enumeration (Γ k)]

def imageSizeBound (A : Type) [Enumeration A] (size : Nat) : Nat :=
  1 + (Enumeration.entries (A := A)).length * (size + 2)

def readSizeBound (σ A : Type) [Enumeration σ] [Enumeration A] (size : Nat) : Nat :=
  imageSizeBound (σ × Option A) (1 + size + size)

def statementSizeBound : TM2.Stmt Γ Λ σ → Nat → Nat
  | .push _ _ next, size => statementSizeBound next (size + imageSizeBound σ size)
  | .peek k _ next, size | .pop k _ next, size => statementSizeBound next (size + readSizeBound σ (Γ k) size)
  | .load _ next, size => statementSizeBound next (size + imageSizeBound σ size)
  | .branch _ yes no, size =>
    4 + 2 * imageSizeBound σ size + statementSizeBound yes size + statementSizeBound no size
  | .goto _, size => size + imageSizeBound σ size
  | .halt, size => size

def stepSizeBound [Enumeration Λ] (code : Λ → TM2.Stmt Γ Λ σ) (size : Nat) : Nat :=
  let choices := Enumeration.entries (A := Option Λ)
  let bounds := choices.map fun label => (label.map (fun l => statementSizeBound (code l) size)).getD size
  1 + choices.length * (1 + size + bounds.foldr max size)

end NPOracle.BoundedTM2
