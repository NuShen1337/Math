import Statement.Inverse.Construction.SlopeData
import Mathlib.Analysis.Convex.Combination

/-! # Joint limits of the score and the rank price, Volume III, Section 12 -/

noncomputable section
namespace BoundaryDomains.Bounds.Loss

open Filter Topology Matrix Plateau
open scoped Classical Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] {E : V → V → Prop}
  {d n k l : ℕ} {z t s b : ℝ} {P : Table V d} {Q : Table V n}

def price (E : V → V → Prop) (P : Table V d) : ℝ :=
  ∑ e ∈ edges E, ((P e.1 * P e.2).rank : ℝ)/d

abbrev Profile := (ℝ × ℝ) × ℝ

def sample (E : V → V → Prop) (P : Table V d) : Profile :=
  ((score P,price E P),traceError E P)

def finiteProfiles (E : V → V → Prop) : Set Profile :=
  {x | ∃ (d : ℕ) (_ : 0 < d) (P : Table V d), (∀ v, IsProjection (P v)) ∧
    sample E P = x}

def region (E : V → V → Prop) : Set (ℝ × ℝ) :=
  {x | (x,0) ∈ closure (finiteProfiles E)}

def face (E : V → V → Prop) : Set ℝ :=
  {b | (soft .complex E,b) ∈ region E}

def topPrice (E : V → V → Prop) := sInf (face E)

def gap (E : V → V → Prop) := soft .complex E - strict .complex E

def copiesOf (E : V → V → Prop) (k : ℕ) (v w : V × Fin k) : Prop := E v.1 w.1

def dilation (k : ℕ) (x : Profile) : Profile :=
  (((k:ℝ)*x.1.1,(k:ℝ)^2*x.1.2),(k:ℝ)^2*x.2)

def shrink (k : ℕ) (x : Profile) : Profile :=
  ((x.1.1/k,x.1.2/(k:ℝ)^2),x.2/(k:ℝ)^2)

end BoundaryDomains.Bounds.Loss
