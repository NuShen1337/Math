import Statement.Foundations.Experiments.Model

/-! # Rational tables with finite or unlimited resource caps -/

noncomputable section
namespace BoundaryDomains

open scoped ENat
variable {V : Type*} {d : ℕ}

/-- An actual positive common denominator. A cap B allows every b ≤ B. -/
def Clears (b : ℕ) (P : Table V d) : Prop :=
  0 < b ∧ ∀ v i j, ∃ a : ℤ, (b:ℂ) * P v i j = (a:ℂ)

/-- Zero is an explicit fallback at an empty budget. With both caps positive
and nonnegative error the zero table attains it. -/
def budgetScores [Fintype V] (E : V → V → Prop) (D B : ℕ∞) (z : ℝ) : Set ℝ :=
  {a | a = 0 ∨ ∃ d : ℕ, 0 < d ∧ (d : ℕ∞) ≤ D ∧ ∃ b : ℕ, (b : ℕ∞) ≤ B ∧
    ∃ P : Table V d, Fits .rational E z P ∧ Clears b P ∧ score P = a}

/-- The capped experiment of Volume I, with ⊤ for either released cap. -/
def budgetValue [Fintype V] (E : V → V → Prop) (D B : ℕ∞) (z : ℝ) : ℝ :=
  sSup (budgetScores E D B z)

end BoundaryDomains
