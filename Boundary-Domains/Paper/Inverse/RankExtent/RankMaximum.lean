import Theoretical.Inverse.RankExtent.RectangularExtent

/-! # The maximum of the normalized rectangular rank -/

noncomputable section
namespace BoundaryDomains.RankRing

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} [Fintype I] [Fintype J] {D : Tower}

theorem maximum_rk (D : Tower) (I J : Type) [Fintype I] [Fintype J] :
    IsGreatest (Set.range (fun A : Matrix I J D.Space => D.rk A))
      ((min (Fintype.card I) (Fintype.card J) : ℕ) : ℝ) := by
  refine ⟨?_,?_⟩
  · rcases le_total (Fintype.card I) (Fintype.card J) with h|h
    · obtain ⟨A,ha⟩ := full_row D h
      exact ⟨A,by dsimp only; rw [← rk_range,ha,rk_one,min_eq_left h]⟩
    obtain ⟨A,ha⟩ := full_row D h
    exact ⟨Aᴴ,by dsimp only; rw [← rk_gram,conjTranspose_conjTranspose,ha,rk_one,min_eq_right h]⟩
  rintro x ⟨A,rfl⟩
  exact rectangular_cap A

end BoundaryDomains.RankRing
