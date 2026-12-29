import Statement.Foundations.Safe.PredicatesForCuts
import Statement.Foundations.GameCoding.DigitAssignment

/-! # A partition given by its colour code and dual levels of the hierarchy -/

noncomputable section
namespace BoundaryDomains.Effective

open scoped Classical

abbrev Coloured := Graph × ℕ × ℕ

def Colouring (w : Coloured) : Prop :=
  w.2.2 < w.2.1^w.1.n ∧ assignment w.1 w.2.1 w.2.2

def FullPartition (w : Coloured) : Prop :=
  Colouring w ∧ w.1.a = (w.2.1 : ℝ)

variable {A : Type} [Alphabet A]

def SigmaTwo (p : A → Prop) : Prop := PiTwo (fun a => ¬ p a)

def SigmaThree (p : A → Prop) : Prop := PiThree (fun a => ¬ p a)

def HardSigmaTwo (p : A → Prop) : Prop :=
  ∀ q : ℕ → Prop, SigmaTwo q → ManyOne q p

def CompleteSigmaTwo (p : A → Prop) : Prop := SigmaTwo p ∧ HardSigmaTwo p

end BoundaryDomains.Effective
