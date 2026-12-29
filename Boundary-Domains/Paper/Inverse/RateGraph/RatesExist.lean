import Paper.Inverse.RateGraph.SlackGraph
import Paper.Inverse.Divisibility.ProgramRealization
import Paper.Inverse.Cubic.CubicConversion

/-! # A connected cubic graph at each positive rational exponent -/

noncomputable section
namespace BoundaryDomains.Rates

open Matrix Finset Program Filter Topology Clock Ordered Real
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {d n m h p k N : ℕ} {F : Coeff} {x y z t b c ε : ℝ} {r : ℚ}
  {V J W : Type}

variable {G : SimpleGraph V} {A : SimpleGraph W} [Fintype V] [Fintype W]
  {u : Bool} {q l : ℕ} {K ρ B δ : ℝ}

open Factor

theorem power_graph (siegel : SiegelFourSquares) (u : Bool) {s : ℚ} (hs : 0 < s)
    (g : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (A : SimpleGraph Y) (Q : ℕ),
      A.Connected ∧ A.IsRegularOfDegree 3 ∧ g ≤ A.girth ∧ Law A Q (size u s) := by
  obtain ⟨h,p,hh,hp,he⟩ := fraction hs
  obtain ⟨V,i,G,q,K,ρ,hg⟩ := Compiler.program_realization siegel (list u h p)
  obtain ⟨Y,j,A,l,B,δ,hc,hr,ha,hx,_⟩ := Cubic.cubic_conversion G (le_max_left 3 g)
  rw [he]
  exact ⟨Y,j,A,q+l,hc,hr,(le_max_right _ _).trans ha,joint_law hh hp hg hx⟩

end BoundaryDomains.Rates
