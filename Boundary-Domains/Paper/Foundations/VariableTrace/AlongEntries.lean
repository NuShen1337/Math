import Theoretical.Foundations.VariableTrace.AlongColumns
import Paper.Foundations.VariableTrace.AlongCriterion

/-! # The eleven-axis block maps descend to the tracial quotient -/

noncomputable section
namespace BoundaryDomains.Along

open Filter Topology Matrix Compiler Program
open scoped Matrix Matrix.Norms.L2Operator

variable {m : ℕ → ℕ} {Z : ∀ i, Axes (expanded m i) (m i)}
variable (hz : ∀ i, Orthogonal (Z i)) {ω : Filter ℕ}

theorem entry_negligible (a b : Axis) (A : Family m) :
    negligible ω (entry hz a b A) ↔ negligible ω A := by
  have he : (fun i => hsSquare ((entry hz a b A).val i)) =
      fun i => hsSquare (A.val i) / 11 := by
    exact funext fun i => axis_error (hz i) a b (A.val i)
  rw [negligible,he,negligible]
  constructor
  · intro h
    have h' := h.mul_const 11
    simp only [div_mul_cancel₀ _ (by norm_num : (11:ℝ) ≠ 0),zero_mul] at h'
    exact h'
  · intro h
    simpa only [zero_div] using h.div_const (11:ℝ)

theorem entry_equivalence (a b : Axis) (A B : Family m) :
    quotient ω (entry hz a b A) = quotient ω (entry hz a b B) ↔
      quotient ω A = quotient ω B := by
  rw [quotient_eq,← entry_sub,entry_negligible,quotient_eq]

theorem insert_class (a b : Axis) (A : Family m) :
    insert hz a b (quotient ω A) = quotient ω (entry hz a b A) := by
  exact (entry_equivalence hz a b _ _).mpr (quotient_out _)

theorem insert_injective (a b : Axis) :
    Function.Injective (insert hz a b (ω := ω)) := by
  intro X Y
  obtain ⟨A,rfl⟩ := quotient_onto _ _ X
  obtain ⟨B,rfl⟩ := quotient_onto _ _ Y
  rw [insert_class,insert_class,entry_equivalence]
  exact id

theorem insert_add (a b : Axis) (X Y : Product m ω) :
    insert hz a b (X+Y) = insert hz a b X + insert hz a b Y := by
  obtain ⟨A,rfl⟩ := quotient_onto _ _ X
  obtain ⟨B,rfl⟩ := quotient_onto _ _ Y
  rw [← map_add,insert_class,insert_class,insert_class,← map_add]
  apply congrArg (quotient ω)
  apply Subtype.ext
  funext i
  change axisMap (Z i) b a (A.val i + B.val i) =
    axisMap (Z i) b a (A.val i) + axisMap (Z i) b a (B.val i)
  simp only [axisMap,Matrix.mul_add,Matrix.add_mul]

theorem insert_smul (a b : Axis) (z : ℂ) (X : Product m ω) :
    insert hz a b (z • X) = z • insert hz a b X := by
  obtain ⟨A,rfl⟩ := quotient_onto _ _ X
  rw [← map_smul,insert_class,insert_class,← map_smul]
  apply congrArg (quotient ω)
  apply Subtype.ext
  funext i
  change axisMap (Z i) b a (z • A.val i) = z • axisMap (Z i) b a (A.val i)
  rw [axisMap,axisMap,Matrix.mul_smul,Matrix.smul_mul]

theorem insert_star (a b : Axis) (X : Product m ω) :
    star (insert hz a b X) = insert hz b a (star X) := by
  obtain ⟨A,rfl⟩ := quotient_onto _ _ X
  rw [insert_class,quotient_star,quotient_star,insert_class,entry_star]

theorem insert_multiply (a b c : Axis) (X Y : Product m ω) :
    insert hz a b X * insert hz b c Y = insert hz a c (X*Y) := by
  obtain ⟨A,rfl⟩ := quotient_onto _ _ X
  obtain ⟨B,rfl⟩ := quotient_onto _ _ Y
  rw [← map_mul,insert_class,insert_class,insert_class,← map_mul,entry_multiply]

theorem insert_off (a b c d : Axis) (h : b ≠ c) (X Y : Product m ω) :
    insert hz a b X * insert hz c d Y = 0 := by
  obtain ⟨A,rfl⟩ := quotient_onto _ _ X
  obtain ⟨B,rfl⟩ := quotient_onto _ _ Y
  rw [insert_class,insert_class,← map_mul,entry_off hz _ _ _ _ h,map_zero]

end BoundaryDomains.Along
