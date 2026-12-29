import Theoretical.Inverse.Matchings.MatchSites
import Theoretical.Inverse.Matchings.MatchCarry
import Theoretical.Foundations.Tables.Compactness

/-! # Rational orthogonal inputs realizing the five site tests -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

theorem reflected_sites (F : Coeff) [NeZero n] {u : ℚ} (hu : ∃ k : ℤ, n*u = k)
    (hl : 0 ≤ u) (hr : u ≤ 1) :
    ∃ X : Table (Fin 5) (8*n), Feasible F X ∧ (∀ i, IsProjection (defect (X i))) ∧
      ∑ i, defect (X i) = ((2+u:ℚ):ℂ) • (1 : Square (8*n)) := by
  obtain ⟨Y,hY,hS⟩ := five_sites hu hl hr
  let X := fun i => sitesMap n (1-(2:ℚ) • Y i)
  have hx (i) : X i = 1-(2:ℂ) • sitesMap n (Y i) := by
    unfold X
    rw [map_sub,map_one,sites_scalar]
    simp
  have hp (i) := sites_projection (hY i).1 (hY i).2
  have he (i) : defect (X i) = sitesMap n (Y i) := by
    rw [hx,(reflected_defect (hp i)).2]
  refine ⟨X,fun i => ⟨by rw [hx]; exact (reflected_defect (hp i)).1,sites_coeff _ _⟩,
    fun i => by rw [he]; exact hp i,?_⟩
  simp only [he,← map_sum,hS,sites_scalar,map_one]

theorem ranks_of_sites {Y : Table (Fin 5) d} (hp : ∀ i, IsProjection (Y i))
    {q : ℚ} (he : ∑ i, Y i = (q:ℂ) • (1 : Square d)) :
    (↑(∑ i, (Y i).rank) : ℝ) = q * d := by
  have ht := congrArg (fun A : Square d => A.trace.re) he
  simpa [trace_sum,Complex.re_sum,fun i => (hp i).trace_eq_rank,trace_smul] using ht

end BoundaryDomains.Program
