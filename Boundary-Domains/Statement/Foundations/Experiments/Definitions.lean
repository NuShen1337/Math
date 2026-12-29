import Statement.Foundations.Experiments.Model
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Coordinate maps, spectral thresholds and score tests -/

noncomputable section
namespace BoundaryDomains

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {K : Type} [RCLike K] {d m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Type*} [Fintype V]

/-- A continuous extension of the score from projection tables. -/
def traceScore (P : Table V d) : ℝ := (∑ v, (P v).trace.re) / d

/-- The projection onto the columns of a full column rank matrix. -/
def columnProjection (B : Matrix (Fin d) ι K) : Block K d d := B * (Bᴴ * B)⁻¹ * Bᴴ

namespace RealBlocks

def rePart (X : Square d) : Square d := X.map fun x => (x.re : ℂ)
def imPart (X : Square d) : Square d := X.map fun x => (x.im : ℂ)

def doubled (X : Square d) :=
  fromBlocks (rePart X) (-(imPart X)) (imPart X) (rePart X)

end RealBlocks

open RealBlocks

/-- Real blocks in the order (real coordinates, imaginary coordinates). -/
def realify : Square d →ₗ[ℝ] Square (d+d) :=
  (reindexLinearEquiv ℝ ℂ finSumFinEquiv finSumFinEquiv).toLinearMap.comp
    ({ toFun := doubled
       map_add' := by
         intro A B
         ext (i|i) (j|j) <;> simp [doubled, rePart, imPart, add_comm]
       map_smul' := by
         intro r A
         change doubled (r • A) = r • doubled A
         ext (i|i) (j|j) <;> simp [doubled, rePart, imPart, Complex.real_smul] } :
      Square d →ₗ[ℝ] Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ)

/-- Eigenvalues of A* A count squared singular values with multiplicity. -/
def squaredValues (A : Square d) : Fin d → ℝ :=
  (isHermitian_conjTranspose_mul_self A).eigenvalues

/-- Values exactly on the boundary are free. -/
def badCount (A : Square d) (z : ℝ) : ℕ :=
  (Finset.univ.filter fun i => z^2 < squaredValues A i).card

/-- The relation may orient each undirected edge once. -/
def violations (E : V → V → Prop) (P : Table V d) (z : ℝ) : ℕ :=
  ∑ v, ∑ u, if E u v then badCount (P u * P v) z else 0

def traceError (E : V → V → Prop) (P : Table V d) : ℝ :=
  (∑ v, ∑ u, if E u v then (P u * P v).trace.re else 0) / d

def dyadic (j : ℕ) : ℝ := (1/2 : ℝ)^j

/-- A direct sum of k copies, with indices transported back to a single Fin. -/
def amplify (k : ℕ) : Square d →ₗ[ℝ] Square (d*k) :=
  (reindexLinearEquiv ℝ ℂ finProdFinEquiv finProdFinEquiv).toLinearMap.comp
    ({ toFun := fun A => blockDiagonal fun _ : Fin k => A
       map_add' := fun A B => blockDiagonal_add (fun _ => A) (fun _ => B)
       map_smul' := fun r A => blockDiagonal_smul r (fun _ => A) } :
        Square d →ₗ[ℝ] Matrix (Fin d × Fin k) (Fin d × Fin k) ℂ)

/-- The physical direct sum differs from the graph disjoint sum. -/
def diagonalPair : (Square d × Square m) →⋆ₙₐ[ℂ] Square (d+m) where
  toFun p := reindex finSumFinEquiv finSumFinEquiv (fromBlocks p.1 0 0 p.2)
  map_zero' := by simp
  map_add' x y := by
    change _ = reindex finSumFinEquiv finSumFinEquiv (fromBlocks x.1 0 0 x.2 +
      fromBlocks y.1 0 0 y.2)
    rw [fromBlocks_add,zero_add,zero_add]
    rfl
  map_smul' c x := by
    change _ = reindex finSumFinEquiv finSumFinEquiv (c • fromBlocks x.1 0 0 x.2)
    rw [fromBlocks_smul,smul_zero,smul_zero]
    rfl
  map_mul' x y := by
    simp only [reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Prod.fst_mul,
      Prod.snd_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  map_star' x := by
    simp only [Prod.fst_star, Prod.snd_star, star_eq_conjTranspose,
      conjTranspose_reindex,fromBlocks_conjTranspose,conjTranspose_zero]

/-- Unnormalized maximum. Using naturals keeps the deficit integral. -/
def peakRank (F : Coeff) (E : V → V → Prop) (z : ℝ) (d : ℕ) : ℕ :=
  sSup {r | ∃ P : Table V d, Fits F E z P ∧ totalRank P = r}

/-- The best score with a positive dimension cap D. -/
def capped (F : Coeff) (E : V → V → Prop) (D : ℕ) (z : ℝ) : ℝ :=
  sSup {a | ∃ d, 0 < d ∧ d ≤ D ∧ optimum F E d z = a}

/-- Improvement over zero error at identical resource budgets. -/
def windowGain (S : ℕ → ℝ → ℝ) (z : ℝ) : ℝ :=
  sSup {a | ∃ d, 0 < d ∧ S d z - S d 0 = a}

end BoundaryDomains
