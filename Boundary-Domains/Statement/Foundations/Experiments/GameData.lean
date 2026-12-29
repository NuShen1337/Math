import Statement.Foundations.Experiments.Definitions

/-! # Scores for the trace window and for the game with a finite penalty

An edge relation lists each charged pair once. Choosing an orientation for
a simple graph gives the sum over unordered edges in Volume I.
-/

noncomputable section
namespace BoundaryDomains

open Filter Topology Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type*} [Fintype V] {E : V → V → Prop} {d : ℕ} {z ε l : ℝ}

def traceSpectrum (E : V → V → Prop) (ε : ℝ) : Set ℝ :=
  {s | ∃ d : ℕ, 0 < d ∧ ∃ P : Table V d, (∀ v, IsProjection (P v)) ∧
      (∀ u v, E u v → (P u * P v).trace.re ≤ (d:ℝ)*ε) ∧ score P = s}

def traceValue (E : V → V → Prop) (ε : ℝ) : ℝ := sSup (traceSpectrum E ε)

def rewardedScores (E : V → V → Prop) (l : ℝ) : Set ℝ :=
  {s | ∃ d : ℕ, 0 < d ∧ ∃ P : Table V d, (∀ v, IsProjection (P v)) ∧
       score P - l * traceError E P = s}

def beta (E : V → V → Prop) (l : ℝ) : ℝ := sSup (rewardedScores E l)

end BoundaryDomains
