import Statement.Bounds.Budget.ChargeMaps
import Statement.Bounds.MetricCuts.HighData
import Mathlib.Analysis.Matrix.Order

/-! # The natural columns and inertia as functions of the spectral projections -/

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

def axes (P : Square d) : Block ℂ d P.rank :=
  if h : ∃ A : Block ℂ d P.rank, Aᴴ*A=1 ∧ A*Aᴴ=P then h.choose else 0

def scale (U : Block ℂ d n) (B : Block ℂ d k) : Square k :=
  (CFC.sqrt ((Uᴴ*B)ᴴ*(Uᴴ*B)))⁻¹

def natural (U : Block ℂ d n) (B : Block ℂ d k) := B * scale U B

def unitCost [Fintype V] (E : V → V → Prop) (U : Block ℂ d n) (W : Frames ℂ d r)
    (p : ℝ) := Real.sqrt ((n:ℝ)^2+inertia E U W p) - n

def costOf [Fintype V] (E : V → V → Prop) (W : Frames ℂ d r) (p : ℝ)
    (R : Square d) (D : ∀ i, Square (r i)) :=
  unitCost E (axes R)
    (r:=fun i => (D i).rank) (fun i => natural (axes R) (W i * axes (D i))) p

end BoundaryDomains.Bounds.Budget
