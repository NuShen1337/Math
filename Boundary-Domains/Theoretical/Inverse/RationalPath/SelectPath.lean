import Theoretical.Inverse.RationalPath.ScalarPath

/-! # Choosing all rational readings by iteration -/

noncomputable section
namespace BoundaryDomains.Clock

open Matrix Finset Program Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n p q N : ℕ} {F : Coeff} {t : ℝ} {A B C D : Square d}

theorem trajectory (hq : 0 < q) (hp : q ≤ p) : Nonempty (Trajectory p q) := by
  have hp' := hq.trans_le hp
  obtain ⟨hb,hb'⟩ := step_bounds hp'
  let I := { y : ℚ // 0 < y ∧ y ≤ 1 }
  have hu : ∀ y : I, ∃ r h : ℚ,
      0 < r ∧ r ≤ 1 ∧ 0 ≤ h ∧ h ≤ 1 ∧ y.val = readRat p q r h :=
    fun y => rational_lift hp' hq (by linarith : 0 < 1-stepRat p) hb
      (by ring) y.property.1 y.property.2
  choose r h hr hu' ha hv he using hu
  have hs : ∀ y : I, 0 < y.val - dropRat p (r y) ∧ y.val - dropRat p (r y) ≤ 1 := by
    intro y
    obtain ⟨_,_,hl,hh⟩ := read_bounds hp' hp (hr y) (hu' y) (ha y) (hv y)
    rw [← he y] at hh
    exact ⟨sub_pos.mpr hh,(sub_le_self _ hl.le).trans y.property.2⟩
  let f := fun y : I => (⟨_,hs y⟩ : I)
  let y₀ : I := ⟨1,by norm_num⟩
  let y := fun j : ℕ => f^[j] y₀
  exact ⟨⟨fun j => (y j).val,fun j => r (y j),fun j => h (y j),rfl,
    fun j => (y j).property.1,fun j => (y j).property.2,
    fun j => ⟨hr _,hu' _,ha _,hv _⟩,fun j => he (y j),fun j => by
      dsimp only [y]
      rw [Function.iterate_succ_apply']⟩⟩

end BoundaryDomains.Clock
