import Theoretical.Inverse.FactorNorm.LeftActionLaws
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.CStarAlgebra.Classes

/-! # The faithful left action defines a normed ring -/

noncomputable section
namespace BoundaryDomains.Tracial

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}

def FiniteFactor.actionNorm (F : FiniteFactor τ) : RingNorm R where
  toFun := leftNorm τ
  map_zero' := F.leftNorm_zero
  add_le' := F.leftNorm_add
  neg' := F.leftNorm_neg
  mul_le' := F.leftNorm_mul
  eq_zero_of_map_eq_zero' X h := (F.length_zero X).mp
    (le_antisymm ((F.length_le_leftNorm X).trans_eq h) (nonneg_length _ _))

abbrev FiniteFactor.actionRing (F : FiniteFactor τ) : NormedRing R :=
  F.actionNorm.toNormedRing

end BoundaryDomains.Tracial
