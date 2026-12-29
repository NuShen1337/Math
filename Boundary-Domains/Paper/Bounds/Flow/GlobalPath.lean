import Theoretical.Bounds.Flow.PreserveUnitary
import Theoretical.Bounds.Flow.Motion
import Theoretical.Bounds.Flow.MassBounds

/-! # Global projection-valued solutions with all ranks preserved -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V]

theorem global_path (hp : ∀ i, IsProjection (P i)) :
    ∃ Q : ℝ → Table V d, IsPath P Q ∧
      ∀ t ≥ 0, ∀ i, IsProjection (Q t i) ∧ (Q t i).rank = (P i).rank := by
  obtain ⟨U,hU,hd,hu⟩ := global_turn hp
  refine ⟨fun t => orbit P (U t),⟨?_,fun t ht => orbit_derivative hp (hu t ht) (hd t ht)⟩,
    fun t ht i => ⟨orbit_proj hp (hu t ht) i,orbit_rank hp (hu t ht) i⟩⟩
  funext i
  simp [hU,orbit]

end BoundaryDomains.Bounds.Flow
