import Statement.Inverse.LayerPrice.BoxData
import Theoretical.Inverse.FieldBalance.FieldCoordinates
import Theoretical.Foundations.Coefficients.EntryAlgebra
import Theoretical.Inverse.Orders.BlockCounts
import Theoretical.Inverse.Division.Slot

/-! # Left and right multiplication within the coefficient unit ball -/

noncomputable section
namespace BoundaryDomains.Controller

open Free Finset Program Matrix Filter Topology
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J V : Type} {d n k : ℕ} {M : Local V I J} {F : Coeff} {p : ℚ}
  {A X Y : Square d} {D : Scale (Square d)} {u : ℕ → ℝ} {t r s : ℝ}

theorem repeat_small (k : ℕ) (h : ‖A‖ ≤ s) : ‖amplify k A‖ ≤ s := by
  have hs := (norm_nonneg _).trans h
  obtain ⟨B,hb,he⟩ := (best_correction (amplify k A) hs).1
  rw [repeated_count _ _ hs,badCount_zero h,zero_mul,Matrix.rank,← Matrix.toLin'_apply',Submodule.finrank_eq_zero,
    LinearMap.range_eq_bot] at he
  have hz : B = 0 := toLin'.injective (he.trans (map_zero _).symm)
  rwa [hz,sub_zero] at hb

theorem InBox.mul (h : InBox F X) (g : InBox F Y) : InBox F (X*Y) :=
  ⟨h.field.mul g.field,(norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) g.small).trans h.small)⟩

theorem InBox.adj (h : InBox F X) : InBox F Xᴴ :=
  ⟨h.field.star,(norm_star X).trans_le h.small⟩

theorem InBox.of_unit (h : X ∈ unitary _) (he : Entries F X) : InBox F X :=
  ⟨he,frame_contraction (Unitary.mem_iff.mp h).1⟩

theorem InBox.proj (h : IsProjection X) (he : Entries F X) : InBox F X :=
  ⟨he,h.norm_le_one⟩

theorem InBox.one (F : Coeff) : InBox F (1 : Square d) :=
  .of_unit (Submonoid.one_mem _) (Entries.one F)

theorem InBox.zero (F : Coeff) : InBox F (0 : Square d) :=
  ⟨Entries.zero _,by rw [norm_zero]; exact zero_le_one⟩

theorem InBox.rep (h : InBox F X) (k : ℕ) : InBox F (amplify k X) := by
  exact ⟨Compiler.amplified_entries h.field k,repeat_small k h.small⟩

end BoundaryDomains.Controller
