import Statement.Inverse.GraphScore.BillData
import Statement.Inverse.Repair.FrameData

/-! # Within a row each control clique has a single occurrence -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

variable (L : J → Row V) (j : J)

theorem trial_injective : Function.Injective (trialAt L j) := by
  rintro (u|x|s) (v|y|t) he <;> simp_all [trialAt]

theorem core_injective : Function.Injective (coreAt L j) := by
  rintro (u|x|s) (v|y|t) he <;> simp_all [coreAt]

theorem hold_injective : Function.Injective (holdAt L j) := by
  rintro (u|⟨x,s⟩) (v|⟨y,t⟩) he <;>
    simp_all [holdAt,(trial_injective L j).eq_iff,(core_injective L j).eq_iff]

theorem mark_injective : Function.Injective (markAt L j) := by
  rintro ((_ | x) | ⟨u,s⟩) ((_ | y) | ⟨v,t⟩) he <;>
    simp_all [markAt,(hold_injective L j).eq_iff,(trial_injective L j).eq_iff]

end BoundaryDomains.Compiler
