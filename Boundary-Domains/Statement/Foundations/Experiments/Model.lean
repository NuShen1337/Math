import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projection tables and physical dimensions

The edge relation can be the adjacency relation of a simple graph. Keeping the
relation as input also allows an oriented list of tests. All matrix norms here
are Euclidean operator norms. The coefficient condition is tested on entries
of a single complex matrix, with rank computed after extension to ℂ.
-/

noncomputable section

namespace BoundaryDomains

open scoped Matrix Matrix.Norms.L2Operator Classical ENat

/-- The four coefficient choices of the projection experiment. -/
inductive Coeff where
  | rational | gaussian | real | complex
  deriving DecidableEq, Repr

/-- Entrywise membership in the indicated subfield of ℂ. -/
def Coeff.admits (F : Coeff) (x : ℂ) : Prop :=
  match F with
  | .rational => ∃ q : ℚ, x = (q : ℂ)
  | .gaussian => ∃ a b : ℚ, x = (a : ℂ) + (b : ℂ) * Complex.I
  | .real => x.im = 0
  | .complex => True

abbrev Block (K : Type) (m n : ℕ) := Matrix (Fin m) (Fin n) K
abbrev Square (d : ℕ) := Block ℂ d d
abbrev Table (V : Type*) (d : ℕ) := V → Square d

/-- Self-adjoint idempotents, including the zero projection. -/
structure IsProjection {K : Type} [RCLike K] {d : ℕ} (P : Block K d d) : Prop where
  hermitian : Pᴴ = P
  idem : P * P = P

/-- The same physical space is used at every vertex. -/
structure Fits {V : Type*} {d : ℕ} (F : Coeff) (E : V → V → Prop)
    (z : ℝ) (P : Table V d) : Prop where
  proj : ∀ v, IsProjection (P v)
  coeff : ∀ v i j, F.admits (P v i j)
  edge : ∀ u v, E u v → ‖P u * P v‖ ≤ z

variable {V : Type*} {d : ℕ}

/-- Total rank, in units of one column. -/
def totalRank [Fintype V] (P : Table V d) : ℕ := ∑ v, (P v).rank

/-- Total rank divided by the ambient dimension alone. -/
def score [Fintype V] (P : Table V d) : ℝ := (totalRank P : ℝ) / d

/-- A resource query always asks for positive physical order. -/
def Reaches [Fintype V] (F : Coeff) (E : V → V → Prop)
    (z τ : ℝ) (d : ℕ) : Prop :=
  0 < d ∧ ∃ P : Table V d, Fits F E z P ∧ τ ≤ score P

/-- Minimum actual cost. A missing witness has infinite cost. -/
def cost [Fintype V] (F : Coeff) (E : V → V → Prop) (z τ : ℝ) : ℕ∞ :=
  if h : ∃ d, Reaches F E z τ d then (Nat.find h : ℕ) else ⊤

/-- All scores at an exact physical order, before taking a budget cap. -/
def scores [Fintype V] (F : Coeff) (E : V → V → Prop) (d : ℕ) (z : ℝ) : Set ℝ :=
  {s | ∃ P : Table V d, Fits F E z P ∧ score P = s}

/-- Fixed-order optimum for a nonnegative tolerance. -/
def optimum [Fintype V] (F : Coeff) (E : V → V → Prop) (d : ℕ) (z : ℝ) : ℝ :=
  sSup (scores F E d z)

/-- Scores at all positive physical orders, in one common window. -/
def spectrum [Fintype V] (F : Coeff) (E : V → V → Prop) (z : ℝ) : Set ℝ :=
  {s | ∃ d : ℕ, 0 < d ∧ s ∈ scores F E d z}

/-- All-order value. The supremum need not be attained. -/
def envelope [Fintype V] (F : Coeff) (E : V → V → Prop) (z : ℝ) : ℝ :=
  sSup (spectrum F E z)

/-- The strict endpoint of the selected coefficient field. -/
def strict [Fintype V] (F : Coeff) (E : V → V → Prop) : ℝ := envelope F E 0

/-- The order of quantifiers is infimum over windows after supremum over orders. -/
def soft [Fintype V] (F : Coeff) (E : V → V → Prop) : ℝ :=
  sInf {a | ∃ z : ℝ, 0 < z ∧ envelope F E z = a}

end BoundaryDomains
