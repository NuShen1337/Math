import Paper.Inverse.ClockProgram.ClockProgram
import Theoretical.Inverse.ClockProgram.RealFrame
import Theoretical.Inverse.ClockProgram.MatrixLower

/-! # Strict prices at every order, with no change of coefficient field -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

variable [Fintype I] [Fintype J] [Fintype V]

theorem strict_lower (hu : UnitStream u) (hp : 0 < (p:ℝ)) (hp' : (p:ℝ)<1)
    (hk : 64 ≤ (k:ℝ)) (hs : ratio p*k ≤ 1/2)
    (h : ∀ d : ℕ, 0 < d → ∀ D : Scale (Square d), D.tr = matrixTr d →
      ∀ Z : ℕ → V → Square d, (∀ n i, Entries F (Z n i)) → ∀ r, 0 ≤ r →
      Snapshot D M r Z → ∀ n, D.rk (Z n M.pay) ≤ u n + (k:ℝ)^(n+1)*r) :
    2 + debit p u ≤ best F (program M p k) 0 := by
  apply strict_charges
  intro d hd D ht Y hY
  exact program_lower (matrix_metric ht) (fun i => (hY i).1) hu hp hp' hk hs
    (h _ hd _ ht _ (trajectory_field hY))

end BoundaryDomains.Controller
