import Paper.Inverse.ClockProgram.ClockProgram
import Paper.Inverse.ClockProgram.ProductLedger
import Paper.Inverse.FiniteTrace.SourceFactor
import Theoretical.Inverse.FactorDimension.FactorModel

/-! # The same price bound on the limiting reading -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable [Fintype I] [Fintype J] [Fintype V]

theorem soft_lower (hu : UnitStream u) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ)<1)
    (hk : 64 ≤ (k:ℝ)) (hs : ratio p*k ≤ 1/2)
    (w : Ultrafilter ℕ) (hw : (w : Filter ℕ) ≤ atTop)
    (h : ∀ D : Scale (Tracial.Product w), (∀ A, D.tr A=(Tracial.tau w A).re) →
      ∀ Z : ℕ → V → Tracial.Product w, ∀ r, 0 ≤ r →
      Snapshot D M r Z → ∀ n, D.rk (Z n M.pay) ≤ u n + (k:ℝ)^(n+1)*r) :
    2 + debit p u ≤ limiting .complex (program M p k) := by
  have hf := Tracial.fixed_factor w hw
  obtain ⟨D,ht,_⟩ := factor_model hf
  apply limit_charges _ hw ht
  intro Y hY
  exact program_lower (factor_metric hf ht) hY hu hp hp' hk hs (h D ht _)

end BoundaryDomains.Controller
