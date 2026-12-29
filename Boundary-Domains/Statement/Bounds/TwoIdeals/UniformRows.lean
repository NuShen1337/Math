import Statement.Inverse.BlockRanks.RankTower
import Statement.Inverse.Construction.BoundedData

/-! # Uniform operator bounds at a prescribed sequence of positive orders -/

noncomputable section
namespace BoundaryDomains.Bounds.TwoIdeals

open Finset Matrix Filter Topology Program RankRing
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {D : Tower}

def boundedRows (D : Tower) : StarSubalgebra ℂ D.Rows where
  carrier := {A | ∃ c : ℝ, ∀ i, ‖A i‖ ≤ c}
  mul_mem' := by
    rintro X Y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a*b,fun i => (norm_mul_le _ _).trans
      (mul_le_mul (ha i) (hb i) (norm_nonneg _) ((norm_nonneg _).trans (ha i)))⟩
  add_mem' := by
    rintro X Y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,fun i => (norm_add_le _ _).trans (add_le_add (ha i) (hb i))⟩
  algebraMap_mem' := by
    intro z
    refine ⟨‖z‖,fun i => ?_⟩
    have : Nonempty (Fin (D.ord i)) := ⟨⟨0,D.pos i⟩⟩
    rw [Algebra.algebraMap_eq_smul_one]
    change ‖z • (1 : Square (D.ord i))‖ ≤ ‖z‖
    rw [norm_smul,norm_one,mul_one]
  star_mem' := by
    rintro X ⟨a,ha⟩
    exact ⟨a,fun i => (norm_star (X i)).trans_le (ha i)⟩

abbrev Family (D : Tower) := ↥(boundedRows D)

def TraceNull (A : Family D) : Prop :=
  Tendsto (fun i => hsSquare (A.val i)) (D.ω : Filter D.index) (𝓝 0)

end BoundaryDomains.Bounds.TwoIdeals
