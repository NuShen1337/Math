import Theoretical.Inverse.Switches.GateBuild
import Theoretical.Inverse.Switches.GatePrice
import Paper.Foundations.GroupProgram.UnitPrice
import Paper.Foundations.GroupProgram.SmallResiduals

/-! # The limiting switch recovers the strict price without changing witness order -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

open RootTable (unitProgram unitCopies)

variable [Fintype J]

theorem limit_switch_price (L : J → Expr V) (F : Coeff) (d : ℕ) :
    price F (limitGate L unitProgram) d 0 = price F L d 0 := by
  exact limited_price F L (fun _ hd _ hu => RootTable.unit_lower hu hd) d

theorem limit_switch_best (L : J → Expr V) (F : Coeff) :
    best F (limitGate L unitProgram) 0 = best F L 0 := by
  exact limited_best F L (fun _ hd _ hu => RootTable.unit_lower hu hd)

theorem limit_switch_vanishes (L : J → Expr V) :
    limiting .complex (limitGate L unitProgram) = 0 := by
  apply limiting_of_residuals
  intro t ht
  obtain ⟨d,hd,T,hT,he⟩ := RootTable.small_residuals unitCopies 2 ht
  exact ⟨d,hd,limited_on L ht.le hT (fun i => (he i).le)⟩

theorem limit_switch_values (L : J → Expr V) (hr : best .rational L 0 = x)
    (hc : best .complex L 0 = x) :
    best .rational (limitGate L unitProgram) 0 = x ∧
    best .complex (limitGate L unitProgram) 0 = x ∧
    limiting .complex (limitGate L unitProgram) = 0 := by
  exact ⟨(limit_switch_best _ _).trans hr,(limit_switch_best _ _).trans hc,
    limit_switch_vanishes L⟩

end BoundaryDomains.Program
