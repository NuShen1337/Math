import Statement.Foundations.Experiments.Definitions
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Combinatorics.SimpleGraph.Basic
import Statement.Inverse.Shared.SharedData

/-! # Projective rank and the Boundary Domains packing profile -/

noncomputable section
namespace PackingToRank

/-!
## The two graph parameters

The definitions of the two questions use only finite square matrices, simple
graphs and the real infimum. In particular they do not refer to a compiler,
a tolerance or an auxiliary graph invariant.
-/

section Basic

open Matrix BoundaryDomains
open scoped Matrix

variable {V : Type*}

/-- A common-rank representation over ℂ in dimension `D`. On nonedges there
is no constraint. Positivity of `r` is imposed when taking ratios. -/
def HasRepresentation (G : SimpleGraph V) (D r : ℕ) : Prop :=
  ∃ P : V → Matrix (Fin D) (Fin D) ℂ,
    (∀ v, (P v)ᴴ = P v ∧ P v * P v = P v ∧ (P v).rank = r) ∧
    ∀ u v, G.Adj u v → P u * P v = 0

/-- The least ambient dimension at common rank `r`, denoted by ξ_[r]. -/
def rankDimension (G : SimpleGraph V) (r : ℕ) : ℕ :=
  sInf {D | HasRepresentation G D r}

/-- All ratios of actual finite-dimensional representations. -/
def ratios (G : SimpleGraph V) : Set ℝ :=
  {x | ∃ D r : ℕ, 0 < r ∧ HasRepresentation G D r ∧ (D : ℝ) / r = x}

/-- The complex projective rank ξ_f. -/
def xiF (G : SimpleGraph V) : ℝ := sInf (ratios G)

/-- The infimum is realized by a finite-dimensional representation. -/
def Attained (G : SimpleGraph V) : Prop := xiF G ∈ ratios G

abbrev Space (d : ℕ) := EuclideanSpace ℂ (Fin d)

/-- A packing may assign the zero space to a vertex. -/
def IsPacking {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (G : SimpleGraph V) (U : V → Submodule ℂ E) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → U u ⟂ U v

variable {d : ℕ}

/-- The space used by a projection in BD's matrix coordinates. -/
def imageSpace (A : Square d) : Submodule ℂ (Space d) :=
  LinearMap.range (toEuclideanLin A)

/-- Orthogonal projection onto a subspace, in the standard basis. -/
def projection (U : Submodule ℂ (Space d)) : Square d :=
  toEuclideanLin.symm U.starProjection.toLinearMap

/-- The two copies are `some (.inl i)` and `some (.inr i)`. The extra vertex is `none`. -/
abbrev Vertex (V : Type*) := Option (V ⊕ V)

def transferAdj (G : SimpleGraph V) : Vertex V → Vertex V → Prop
  | some (.inl i), some (.inl j) => i ≠ j
  | some (.inr i), some (.inr j) => G.Adj i j
  | some (.inl i), some (.inr j) => i ≠ j
  | some (.inr i), some (.inl j) => i ≠ j
  | none, some (.inr _) | some (.inr _), none => True
  | _, _ => False

/-- The graph F(G) of the packing-to-rank transformation. -/
def transfer (G : SimpleGraph V) : SimpleGraph (Vertex V) where
  Adj := transferAdj G
  symm := by
    constructor
    rintro (_ | (i | i)) (_ | (j | j)) h <;> simp only [transferAdj] at *
    all_goals first | contradiction | trivial | exact Ne.symm h | exact h.symm
  loopless := by
    constructor
    rintro (_ | (i | i)) <;> simp [transferAdj]

variable [Fintype V]

/-- Maximum total rank M_G(d), before division by the dimension. -/
abbrev packingRank (G : SimpleGraph V) (d : ℕ) : ℕ := peakRank .complex G.Adj 0 d

/-- Projective packing number α_p(G), with exact orthogonality on edges. -/
abbrev packingNumber (G : SimpleGraph V) : ℝ := strict .complex G.Adj

/-- First positive ambient dimension with at least `r` units of total rank. -/
def packingBudget (G : SimpleGraph V) (r : ℕ) : ℕ :=
  sInf {m | 0 < m ∧ r ≤ packingRank G m}

/-- A packing attains the all-order supremum at positive dimension. -/
def PackingAttained (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, 0 < m ∧ (packingRank G m : ℝ) / m = packingNumber G

end Basic

/-! ## The seven-matrix integer optimization problem -/

section Seven

open BoundaryDomains Matrix
open scoped Matrix

def lambda : ℝ := (10 - Real.sqrt 2) / 4

/-- The five site ranks and the two residual ranks with weights five.
The square in the first residual is `V² + (Vᴴ)² + 2I` for unitary V. -/
def sevenCost {d : ℕ} (U : Fin 5 → Square d) (V W : Square d) : ℕ :=
  (∑ i, (1 - U i).rank) +
    (5 * ((V + Vᴴ)^2 - W - Wᴴ).rank +
     5 * (V + Vᴴ - ∑ i, (U i + (U i)ᴴ)).rank)

/-- Costs of actual tuples of seven complex unitaries of the given size. -/
def sevenCosts (d : ℕ) : Set ℕ :=
  {k | ∃ (U : Fin 5 → Square d) (V W : Square d),
    (∀ i, U i ∈ unitary (Square d)) ∧ V ∈ unitary (Square d) ∧ W ∈ unitary (Square d) ∧
    sevenCost U V W = k}

end Seven

/-! ## The three-unitary rank problem -/

section Twist

open BoundaryDomains Matrix
open scoped Matrix

def twistCost {d : ℕ} (T U V : Square d) : ℕ :=
  ((2 : ℂ) • (T + Tᴴ) - 1).rank + (U * T - T * U).rank +
    (V * T - T * V).rank + (U * V - T * V * U).rank

def twistCosts (d : ℕ) : Set ℕ :=
  {k | ∃ T U V : Square d, T ∈ unitary (Square d) ∧ U ∈ unitary (Square d) ∧
    V ∈ unitary (Square d) ∧ twistCost T U V = k}

end Twist

/-! ## First budgets at a prescribed additive error -/

section Budget

variable {V : Type*}

/-- Least positive common rank allowed by the error tolerance. -/
def rankBudget (H : SimpleGraph V) (ε : ℝ) : ℕ :=
  sInf {r : ℕ | 0 < r ∧ (rankDimension H r : ℝ) / r ≤ xiF H + ε}

/-- Least ambient dimension allowed by the same tolerance. -/
def dimBudget (H : SimpleGraph V) (ε : ℝ) : ℕ :=
  sInf {D : ℕ | ∃ r : ℕ, 0 < r ∧ HasRepresentation H D r ∧ (D : ℝ) / r ≤ xiF H + ε}

/-- Explicit constants bounding both first budgets on the entire interval (0,1]. -/
def BudgetBounds (H : SimpleGraph V) (s : ℝ → ℝ) (c C : ℝ) : Prop :=
  0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    c ≤ s ε * rankBudget H ε ∧ rankBudget H ε ≤ dimBudget H ε ∧ s ε * dimBudget H ε ≤ C

/-- Use `Real.sqrt` for growth like ε^(-1/2) and `id` for growth like ε^(-1). -/
def BudgetScale (H : SimpleGraph V) (s : ℝ → ℝ) : Prop :=
  ∃ c C : ℝ, BudgetBounds H s c C

end Budget

/-! ## Rational input lists for the two applications of the compiler -/

section Programs

open BoundaryDomains BoundaryDomains.Program

def quadraticTest (b : ℚ) : IntervalTest :=
  ⟨2, b, Polynomial.C (1 / 4) *
    (Polynomial.C 2 - (Polynomial.C 10 - Polynomial.C 4 * Polynomial.X)^2)⟩

def twistProgram : Fin 4 → Program.Expr (Fin 3) :=
  let T : Program.Expr (Fin 3) := .var 0
  let U : Program.Expr (Fin 3) := .var 1
  let V : Program.Expr (Fin 3) := .var 2
  ![difference (.mul (.const 2) (.add T (.adj T))) (.const 1),
    difference (.mul U T) (.mul T U),
    difference (.mul V T) (.mul T V),
    difference (.mul U V) (.mul (.mul T V) U)]

end Programs

end PackingToRank
