import Statement.Bounds.LayerPrice.SliceData
import Statement.Bounds.LayerIntegral.LevelData

/-! # Spectral prices and their height integral -/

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

open MeasureTheory

variable [Fintype V] {D : ∀ i, Square (r i)}

def atLevel (E : V → V → Prop) (W : Frames ℂ d r) (h : H.PosDef)
    (hD : ∀ i, (D i).PosDef) (p w : ℝ) :=
  costOf E W p (spectral h (Real.exp w))
    (fun i => spectral (hD i) (Real.exp (w+Real.log (1+p))))

def fee (E : V → V → Prop) (W : Frames ℂ d r) (h : H.PosDef)
    (hD : ∀ i, (D i).PosDef) (p L : ℝ) :=
  ∫ w in Set.Ioo (0:ℝ) L, atLevel E W h hD p w

def parameter (V : Type) [Fintype V] (T : ℝ) := 5*(Fintype.card V:ℝ)^2*T

def charge (E : V → V → Prop) (W : Frames ℂ d r) (h : H.PosDef)
    (hD : ∀ i, (D i).PosDef) (R : ℕ) (T : ℝ) :=
  fee E W h hD (parameter V T) (Fintype.card V*T) / (R*T)

end BoundaryDomains.Bounds.Budget
