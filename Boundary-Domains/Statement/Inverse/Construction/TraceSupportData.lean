import Statement.Inverse.Programs.ProgramData

/-! # Right support in a tracial product, on representatives

A bounded matrix sequence represents zero exactly when its normalized
squared Hilbert–Schmidt norm tends to zero along the given filter.
The support of A acts as the identity on the right of A and annihilates
every bounded right multiplier annihilated by A. In particular P ≤ Q
for every projection class Q satisfying AQ = A, by taking B = 1-Q.
-/

noncomputable section
namespace BoundaryDomains.Program

open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator
variable {V : Type*} {d m k : ℕ} {F : Coeff}

/-- The two conditions express equality of the right annihilators of A
and P in the quotient. The testing sequences need no idempotence. -/
structure RightSupport (ω : Filter ℕ) (A P : ∀ n, Square n) : Prop where
  projection : ∀ n, IsProjection (P n)
  supported : Tendsto (fun n => hsSquare (A n * (1-P n))) ω (𝓝 0)
  minimal : ∀ B : ∀ n, Square n, (∃ C : ℝ, ∀ n, ‖B n‖ ≤ C) →
    Tendsto (fun n => hsSquare (A n * B n)) ω (𝓝 0) →
      Tendsto (fun n => hsSquare (P n * B n)) ω (𝓝 0)

variable {J : Type*} [Fintype J]

def supportMass (P : J → Square d) : ℝ :=
  ∑ i, ((P i).rank : ℝ)/d

def supportCosts (ω : Filter ℕ) (L : J → Expr V) : Set ℝ :=
  {x | ∃ (X : ∀ n, Table V n) (P : ∀ n, J → Square n),
    (∀ n, Feasible .complex (X n)) ∧
    (∀ i, RightSupport ω (fun n => eval (X n) (L i)) (fun n => P n i)) ∧
    Tendsto (fun n => supportMass (P n)) ω (𝓝 x)}

end BoundaryDomains.Program
