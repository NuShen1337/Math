import Statement.ProjectiveRank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.DeriveFintype

/-!
# The common-rank problem over several fields

The matrix predicates below use the actual dimension or matrix rank as the
first argument. Positive block size is imposed when passing to ratios.
-/

noncomputable section
open Matrix Module
open scoped Matrix
namespace TreeRank
open PackingToRank (Vertex transfer)

universe u v
variable {V J : Type}

abbrev Mat (K : Type u) (I : Type) := Matrix I I K

/-- Projective representations of the conflict graph. -/
def Proj (K : Type u) [Field K] [StarRing K] (H : SimpleGraph V) (D r : ℕ) : Prop :=
  ∃ X : V → Mat K (Fin D),
    (∀ v, (X v)ᴴ = X v ∧ X v * X v = X v ∧ (X v).rank = r) ∧
    ∀ v w, H.Adj v w → X v * X w = 0

/-- A fitting matrix has *actual* rank D. There is no symmetry assumption. -/
def Fit (K : Type u) [Field K] [Fintype V] (G : SimpleGraph V) (D r : ℕ) : Prop :=
  ∃ M : Mat K (V × Fin r),
    (∀ v a b, M (v,a) (v,b) = if a = b then 1 else 0) ∧
    (∀ v w, v ≠ w → ¬ G.Adj v w → ∀ a b, M (v,a) (w,b) = 0) ∧ M.rank = D

/-- Ambient dimension of the packing before the private blocks are added. -/
def order (k : ℕ) := 8 * (2 ^ (k+1) - 1)
def common (k : ℕ) := 1118 * order k - 8
def budget (k : ℕ) := 3244 * common k + order k

def value : ℝ := 3244 + 1 / 1118

def ratioSet (M : ℕ → ℕ → Prop) : Set ℝ :=
  {x | ∃ D r : ℕ, 0 < r ∧ M D r ∧ (D : ℝ) / r = x}

def infimum (M : ℕ → ℕ → Prop) := sInf (ratioSet M)

/-- The common profile. The least dimension is the least actual fitting
matrix rank in a Haemers model. -/
structure Sharp (M : ℕ → ℕ → Prop) : Prop where
  endpoint : infimum M = value
  no_min : infimum M ∉ ratioSet M
  lower : ∀ D r, 0 < r → M D r → value + 1 / (1118 * (r : ℝ)) ≤ (D : ℝ) / r
  minimum : ∀ k, IsLeast {D | M D (common k)} (budget k)

variable [Fintype V]

/-- The union of *finite* fitting ratios, before taking the infimum. -/
def AnyFit (G : SimpleGraph V) (D r : ℕ) : Prop :=
  ∃ (K : Type u) (_ : Field K), Fit K G D r

/-- Fractional Haemers bound over a fixed field. -/
def haemers (K : Type u) [Field K] (G : SimpleGraph V) := infimum (Fit K G)

/-- The infimum of the fieldwise bounds, including characteristic two. -/
def across (G : SimpleGraph V) : ℝ :=
  sInf {x | ∃ (K : Type u) (_ : Field K), haemers K G = x}

/-- One graph with the complement convention for projective rank. The two
field infima are stated separately, as are the lower bounds for every field.
All four profiles use precisely the same positive ranks and dimensions. -/
structure Simultaneous (G : SimpleGraph V) : Prop where
  size : Fintype.card V = 6489
  edges : Nat.card G.edgeSet = 5257050
  real_model : Sharp (Proj ℝ Gᶜ)
  complex_model : Sharp (Proj ℂ Gᶜ)
  fields : ∀ (K : Type u) [Field K], ringChar K ≠ 2 → Sharp (Fit K G)
  union_model : Sharp (AnyFit.{u} G)
  field_infimum : across.{u} G = value
  every_fit : ∀ (K : Type u) [Field K] (D r : ℕ), 0 < r → Fit K G D r →
    value + 1 / (1118 * (r : ℝ)) ≤ (D : ℝ) / r
  exceptional : ∀ (K : Type u) [Field K], ringChar K = 2 →
    value < 3244 + 59 / 65961 ∧ 3244 + 59 / 65961 ≤ haemers K G

end TreeRank
end
