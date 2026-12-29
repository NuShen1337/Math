import Statement.Bounds.Spectra.LogMatrix
import Mathlib.NumberTheory.Height.NumberField

/-! # The field of entries and a single field containing the spectrum -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Filter Real Topology
open scoped Classical

variable {x y s t : ℝ}

open Matrix Polynomial
open scoped ComplexOrder Matrix

variable {n : ℕ} {H : Square n}

open NumberField Height Module

structure AlgebraicGram where
  dimension : ℕ
  mat : Square dimension
  pos : mat.PosSemidef
  nonzero : 0 < dimension
  trace : mat.trace = dimension
  integral : ∀ i j, IsIntegral ℚ (mat i j)

def data (g : AlgebraicGram) := read g.pos g.nonzero g.trace

def entryField (g : AlgebraicGram) :=
  IntermediateField.adjoin ℚ (Set.range fun p : Fin g.dimension × Fin g.dimension =>
    g.mat p.1 p.2)

instance finiteEntries (g : AlgebraicGram) : NumberField (entryField g) := by
  let : FiniteDimensional ℚ (entryField g) :=
    IntermediateField.finiteDimensional_adjoin (by
      rintro _ ⟨p,rfl⟩
      exact g.integral _ _)
  exact NumberField.of_module_finite ℚ (entryField g)

def overEntries (g : AlgebraicGram) : Matrix (Fin g.dimension) (Fin g.dimension) (entryField g) :=
  Matrix.of fun i j => ⟨g.mat i j,IntermediateField.subset_adjoin _ _ ⟨(i,j),rfl⟩⟩

def eigenField (g : AlgebraicGram) :=
  IntermediateField.adjoin (entryField g) (Set.range fun i => ((data g).value i : ℂ))

def eigen (g : AlgebraicGram) (i : Fin (data g).size) : eigenField g :=
  ⟨((data g).value i : ℂ),IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩

def firstPrice (g : AlgebraicGram) :=
  sSup {x : ℝ | ∃ z : entryField g, (z:ℂ) = (pseudoDet (data g) : ℂ) ∧ logHeight₁ z = x}

def secondPrice (g : AlgebraicGram) [NumberField (eigenField g)] :=
  (finrank ℚ (entryField g) : ℝ) *
    ∑ i, logHeight₁ (eigen g i) / (finrank ℚ (eigenField g) : ℝ)

end BoundaryDomains.Bounds.LogPotential
