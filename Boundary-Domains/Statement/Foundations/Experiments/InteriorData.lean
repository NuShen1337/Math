import Statement.Foundations.Experiments.Model

/-! # Two readings at one physical order -/

noncomputable section
namespace BoundaryDomains
open Filter Topology

variable {V : Type*} [Fintype V]

def mixedScores (F : Coeff) (E : V → V → Prop) (θ z : ℝ) : Set ℝ :=
  {s | ∃ d : ℕ, 0 < d ∧ optimum F E d z ^ (1-θ) * optimum F E d 0 ^ θ = s}

def interior (F : Coeff) (E : V → V → Prop) (θ : ℝ) : ℝ :=
  limUnder (𝓝[>] 0) fun z => sSup (mixedScores F E θ z)

end BoundaryDomains
