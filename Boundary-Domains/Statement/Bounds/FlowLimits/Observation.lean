import Statement.Bounds.Flow.FlowData

/-! # Strict starts, finite-time observations and limiting readings -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

open Filter Topology

structure Run (E : V → V → Prop) where
  order : ℕ
  initial : Table V order
  path : ℝ → Table V order
  order_pos : 0 < order
  positive : 0 < totalRank initial
  fits : Fits .complex E 0 initial
  solves : IsPath initial path
  proj : ∀ t ≥ 0, ∀ i, IsProjection (path t i)
  ranks : ∀ t ≥ 0, ∀ i, (path t i).rank = (initial i).rank

def Run.reading (v : Run E) (T : ℝ) := value v.initial (v.path T)

def best (E : V → V → Prop) (T : ℝ) :=
  sSup (Set.range (fun v : Run E => v.reading T))

def restricted (E : V → V → Prop) (D : ℕ) (T : ℝ) :=
  sSup {a | ∃ v : Run E, v.order ≤ D ∧ v.reading T = a}

def terminal (E : V → V → Prop) :=
  sSup {a | ∃ v : Run E, Tendsto v.reading atTop (𝓝 a)}

end BoundaryDomains.Bounds.Flow
