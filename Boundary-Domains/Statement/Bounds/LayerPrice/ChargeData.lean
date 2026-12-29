import Statement.Bounds.LayerPrice.FieldCut
import Statement.Bounds.FlowLimits.Observation

/-! # The two suprema over strict starts on the span of their columns -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Unitary Module Inertia
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}
variable {t L : ℝ} {X Y : Square d}
open Flow Spectral

variable [Fintype V]

/-- Coordinates for the initial columns and their transported metric. -/
structure Trial (E : V → V → Prop) extends Run E where
  full : (mass initial).rank = order
  W : Frames ℂ order (fun i => (initial i).rank)
  ortho : Ortho W
  spans : ∀ i, W i*(W i)ᴴ = initial i
  forward : ℝ → Square order
  backward : ℝ → Square order
  transport : Transport path forward backward
  positiveMetric : ∀ t ≥ 0, (metric (forward t)).PosDef
  positiveBlock : ∀ t ≥ 0, ∀ i, (compressed (metric (forward t)) (W i)).PosDef

def Trial.penalty (v : Trial E) (T : ℝ) :=
  charge E v.W (v.positiveMetric (max T 0) (le_max_right ..))
    (v.positiveBlock (max T 0) (le_max_right ..)) (totalRank v.initial) T

def Trial.adjusted (v : Trial E) (T : ℝ) :=
  v.toRun.reading T / (1+v.penalty T)

def unadjusted (E : V → V → Prop) (T : ℝ) :=
  sSup (Set.range (fun v : Trial E => v.toRun.reading T))

def corrected (E : V → V → Prop) (T : ℝ) :=
  sSup (Set.range (fun v : Trial E => v.adjusted T))

def delta (V : Type) [Fintype V] (T : ℝ) := (1+Real.log (1+parameter V T))/T

end BoundaryDomains.Bounds.Budget
