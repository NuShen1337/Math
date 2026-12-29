import Theoretical.Inverse.CostSwitching.FourTests
import Theoretical.Inverse.CostSwitching.WindowSoft
import Paper.Inverse.JointCosts.SwitchOrders
import Paper.Inverse.Divisibility.ProgramRealization

/-! # Compiling arbitrary programs of known common strict cost -/

noncomputable section
namespace BoundaryDomains.Joint

open Real Filter Topology Program Clock Factor
open scoped Classical

variable {V W U : Type} [Fintype V] [Fintype W] [Fintype U]
  {G : SimpleGraph V} {H : SimpleGraph W} {X : SimpleGraph U} {L : Curve}
  {F : Coeff} {z t s u v a b K ρ : ℝ} {d m n q k M : ℕ}

variable {J A I B : Type} [Fintype J] [Fintype I]

theorem arithmetic_layer (siegel : SiegelFourSquares) (L : Curve) (P : J → Expr A)
    (hu : ∀ F : Coeff, best F P 0 = u) :
    ∃ (Y : Type) (_ : Fintype Y) (H : SimpleGraph Y) (q : ℕ), CostLayer L H q u 0 := by
  obtain ⟨Y,i,H,q,C,r,h⟩ := Compiler.program_realization siegel (arithmetic P)
  obtain ⟨hr,hc,_⟩ := arithmetic_switch P (hu .rational)
  exact ⟨Y,i,H,q,⟨by linarith [h.strictValue .rational],by linarith [h.strictValue .complex],
    compiled_cap h,compiled_upper h one_pos (arithmetic_orders L P)⟩⟩

theorem limiting_layer (siegel : SiegelFourSquares) (L : Curve) (P : J → Expr A)
    (hv : ∀ F : Coeff, best F P 0 = v) :
    ∃ (Y : Type) (_ : Fintype Y) (H : SimpleGraph Y) (q : ℕ), CostLayer L H q 0 v := by
  obtain ⟨Y,i,H,q,C,r,h⟩ :=
    Compiler.program_realization siegel (limitGate P RootTable.unitProgram)
  have he (F : Coeff) := (limit_switch_best P F).trans (hv F)
  exact ⟨Y,i,H,q,⟨by linarith [h.strictValue .rational,he .rational],
    by linarith [h.strictValue .complex,he .complex],compiled_cap h,
    compiled_upper h one_pos (limiting_orders L P)⟩⟩

theorem quartic_layer (siegel : SiegelFourSquares) (L : Curve) :
    ∃ (Y : Type) (_ : Fintype Y) (H : SimpleGraph Y) (q : ℕ), CostLayer L H q 4 0 := by
  obtain ⟨Y,i,H,q,C,r,h⟩ := Compiler.program_realization siegel fourQuartics
  exact ⟨Y,i,H,q,⟨by linarith [h.strictValue .rational,four_rational],
    by linarith [h.strictValue .complex,four_complex],compiled_cap h,
    compiled_upper h one_pos (four_positive L)⟩⟩

end BoundaryDomains.Joint
