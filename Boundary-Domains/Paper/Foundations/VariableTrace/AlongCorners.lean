import Paper.Foundations.VariableTrace.AlongEntries
import Paper.Foundations.VariableTrace.AlongState
import Theoretical.Foundations.Corners.CornerRead

/-! # Every axis gives a full corner with trace rescaled by eleven -/

noncomputable section
namespace BoundaryDomains.Along

open Filter Topology Matrix Compiler Program
open scoped Matrix Matrix.Norms.L2Operator

variable {m : ℕ → ℕ} {Z : ∀ i, Axes (expanded m i) (m i)}
variable (hz : ∀ i, Orthogonal (Z i)) {ω : Filter ℕ}

theorem trace_corner (w : Ultrafilter ℕ) (a : Axis) (X : Product m w) :
    11 * tau (expanded m) w (insert hz a a X) = tau m w X := by
  obtain ⟨A,rfl⟩ := quotient_onto _ _ X
  rw [insert_class]
  apply tendsto_nhds_unique _ (tau_limit w A)
  apply ((tau_limit w (entry hz a a A)).const_mul 11).congr
  intro i
  rw [Tracial.mean,Tracial.mean,entry_at,axis_trace (hz i),expanded,Nat.cast_mul,Nat.cast_ofNat,
    ← div_div,← mul_div_assoc,mul_div_cancel₀ _ (by norm_num : (11:ℂ) ≠ 0)]

theorem corner_cover (ω : Filter ℕ) :
    ∑ a : Axis, insert hz a a (1 : Product m ω) = 1 := by
  simp_rw [← map_one (quotient (m := m) ω),insert_class]
  rw [← map_sum,← map_one (quotient (m := expanded m) ω)]
  apply congrArg (quotient ω)
  apply Subtype.ext
  funext i
  let atIndex : Family (expanded m) →+ Square (expanded m i) :=
    { toFun := fun A => A.val i
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change atIndex (∑ a : Axis, entry hz a a 1) = 1
  rw [map_sum]
  change (∑ a : Axis, axisMap (Z i) a a 1) = 1
  simp only [axisMap,Matrix.mul_one]
  exact (hz i).cover

theorem in_corner (a : Axis) (Y : Product (expanded m) ω) :
    (∃ X : Product m ω, insert hz a a X = Y) ↔
      insert hz a a 1 * Y * insert hz a a 1 = Y := by
  constructor
  · rintro ⟨X,rfl⟩
    rw [insert_multiply,insert_multiply,one_mul,mul_one]
  · obtain ⟨B,rfl⟩ := quotient_onto _ _ Y
    intro h
    obtain ⟨c,hc⟩ := B.property
    let A : Family m := ⟨fun i => (Z i a)ᴴ * B.val i * Z i a,c,
      fun i => (frame_squeeze ((hz i).iso a) _).trans (hc i)⟩
    refine ⟨quotient ω A,Eq.trans ?_ h⟩
    rw [insert_class,← map_one (quotient (m := m) ω),insert_class,← map_mul,← map_mul]
    apply congrArg (quotient ω)
    apply Subtype.ext
    funext i
    change axisMap (Z i) a a ((Z i a)ᴴ * B.val i * Z i a) =
      axisMap (Z i) a a 1 * B.val i * axisMap (Z i) a a 1
    simp only [axisMap,Matrix.mul_one,Matrix.mul_assoc]

theorem reference_corner (a : Axis) (X : Product m ω) :
    let V := insert hz a 0 (1 : Product m ω)
    star V * V = insert hz 0 0 1 ∧ V * star V = insert hz a a 1 ∧
      V * insert hz 0 0 X * star V = insert hz a a X ∧
      star V * insert hz a a X * V = insert hz 0 0 X := by
  simp only [insert_star,star_one,insert_multiply,one_mul,mul_one,and_self]

end BoundaryDomains.Along
