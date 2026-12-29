import Theoretical.Inverse.TraceMetric.TracePair
import Theoretical.Inverse.Pullback.EnergyCore
import Statement.Inverse.ClockProgram.NewLocalData

/-! # Intrinsic trace estimates in a finite factor -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}

theorem factor_metric {S : Scale R} (h : Tracial.FiniteFactor τ) (ht : ∀ X, S.tr X=(τ X).re) :
    Metric S := by
  constructor
  · intro B
    rw [energy,ht]
    exact h.nonneg B
  · intro B
    rw [ht,h.adjoint,Complex.star_def,Complex.conj_re,ht]
  · intro s B
    rw [ht,h.linear,Complex.re_ofReal_mul,ht]
  · intro s B
    rw [h.star_scale,Complex.star_def,Complex.conj_ofReal]

end BoundaryDomains.Controller
