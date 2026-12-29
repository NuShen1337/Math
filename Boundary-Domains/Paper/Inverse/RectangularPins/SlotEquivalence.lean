import Theoretical.Inverse.RectangularPins.SlotIsometry
import Theoretical.Inverse.RectangularPins.TraceBoundary

/-! # The exact interval certified by two comparisons -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Filter Topology Finset Program Tracial
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J K L R V : Type} {d k l u : ℕ}

variable [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}

theorem interval_in_factor (F : FiniteFactor τ) {P : R} (ha : star P=P) (hi : P*P=P)
    (hk : 0 < k) (hl : l ≤ u) (hu : u ≤ k) :
    (∃ X Y : Matrix (Fin k) (Fin k) R,
      Xᴴ*X=zone R k l ∧ repeatSlot k P * X=X ∧
      Yᴴ*Y=repeatSlot k P ∧ zone R k u * Y=Y) ↔
    (l:ℝ)/k ≤ (τ P).re ∧ (τ P).re ≤ (u:ℝ)/k := by
  have h := projection_repeat ha hi k
  have h1 := comparison_iff F (projection_zone R k l) h
  have h2 := comparison_iff F h (projection_zone R k u)
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [mtrace_zone F (hl.trans hu),mtrace_repeat] at h1
  rw [mtrace_zone F hu,mtrace_repeat] at h2
  rw [div_le_iff₀ hp,le_div_iff₀ hp,mul_comm (τ P).re,← h1,← h2]
  constructor
  · rintro ⟨X,Y,hx,hx',hy,hy'⟩
    exact ⟨⟨X,hx,hx'⟩,⟨Y,hy,hy'⟩⟩
  · rintro ⟨⟨X,hx,hx'⟩,⟨Y,hy,hy'⟩⟩
    exact ⟨X,Y,hx,hx',hy,hy'⟩

end BoundaryDomains.RankRing
