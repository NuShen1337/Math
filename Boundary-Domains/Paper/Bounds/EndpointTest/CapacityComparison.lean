import Paper.Bounds.EndpointTest.TraceComparison
import Paper.Bounds.EndpointTest.RankComparison

/-! # The missing-edge comparison at every rational capacity and every prime -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem capacity_comparison [Fintype V] [Nonempty V] (G : V → V → Prop)
    (hb : 0 < b) (hk : 0 < k) :
    ∃ n t, Setup G b k n t ∧ 0 < delta t k ∧ delta t k < 1 ∧
      ∀ (F : Coeff) (p : ℕ), p.Prime →
        sInf (rankSet F G b k n t p) = benchmark F G b k t ∧
        sInf (coordSet F G b k n t p) = benchmark F G b k t ∧
        (sInf (traceSet F G b k n t p) = 0 ↔ (k : ℝ)/b ≤ soft .complex G) := by
  obtain ⟨n,t,h⟩ := choose_setup G b k
  exact ⟨n,t,h,(h.scale hk).1,(h.scale hk).2,fun F p hp =>
    ⟨(rank_comparison h hb hk F p).1,(rank_comparison h hb hk F p).2,
      trace_comparison h hb hk hp F⟩⟩

end BoundaryDomains.Bounds.Capacity
