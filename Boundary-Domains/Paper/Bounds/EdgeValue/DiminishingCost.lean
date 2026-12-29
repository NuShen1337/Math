import Theoretical.Bounds.EdgeValue.PolicyControl
import Paper.Bounds.EdgeValue.PriceComparison
import Paper.Bounds.EndpointTest.TraceComparison

/-! # Vanishing trace at bounded prices is equivalent to passing the strict threshold -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Filter Topology Program Congruence Panels Real
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}
  {u v z c h a : ℝ}

variable [Fintype V]

theorem coordinate_window (S : Schedule F G p) (hb : 0 < b) (hk : 0 < k)
    (hK : (k:ℝ)/b ≤ strict F G) (hx : 0 < x) :
    ∃ (d : ℕ) (T : Table (Board G b k (S.pad b k)) d),
      Valid F G b k (S.pad b k) (S.length b k) p T ∧ S.rate b k d T = 0 ∧
      mass (reading G b k (S.pad b k) (S.length b k) T) < x := by
  have hs := S.setup b k hb hk
  obtain ⟨d,P,ha,hc⟩ := measured_nonempty hs hb hk F p
  have hn : (coordSet F G b k (S.pad b k) (S.length b k) p).Nonempty := ⟨_,d,P,ha,hc,rfl⟩
  have he := (rank_comparison hs hb hk F p).2.trans ((benchmark_zero F G hb hk _).mpr hK)
  obtain ⟨_,⟨m,Q,hu,hq,rfl⟩,hm⟩ := exists_lt_of_csInf_lt hn (he.trans_lt hx)
  obtain ⟨T,ht,rfl⟩ := hu.lift
  exact ⟨m,T,ht,(S.priced b k hb hk m T ht).2 hq,hm⟩

theorem bounded_approach_iff (S : Schedule F G p) (hp : p.Prime) (hb : 0 < b) (hk : 0 < k) :
    BoundedApproach S b k ↔ (k:ℝ)/b ≤ strict F G := by
  have hs := S.setup b k hb hk
  constructor
  · rintro ⟨D,T,B,hv,hu,ht⟩
    apply (benchmark_zero F G hb hk (S.length b k)).mp
    apply bounded_lines (y := B) ht (benchmark_nonneg _ _ _ _ _)
    intro u h₀ i
    have hl := lower_rank hs hb hk (hv i).measured
    have hr := (S.priced b k hb hk).line hp (hv i) u
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans
      (hr.trans (add_le_add_left (hu i) _))
  · intro hK
    choose D T hv he hx using fun i : ℕ => coordinate_window S hb hk hK
      (show 0 < 1/((i:ℝ)+1) by positivity)
    exact ⟨D,T,0,hv,fun i => (he i).le,vanishing_fractions _
      (fun i => trace_nonnegative hs hk (hv i).measured) (fun i => (hx i).le)⟩

theorem fee_growth (hs : Setup G b k n t) (hb : 0 < b) (hk : 0 < k) (hp : p.Prime)
    {H : Tariff G b k n} (hh : Priced F G b k n t p H)
    {T : Table (Board G b k n) d} (hv : Valid F G b k n t p T)
    (hm : 0 < mass (reading G b k n t T))
    (hc : mass (reading G b k n t T) < benchmark F G b k t) :
    benchmark F G b k t * Real.log (benchmark F G b k t / mass (reading G b k n t T)) ≤
      H d T := by
  exact required_fee (measured_positive hv.measured) hv.2.1 hp (hh d T hv).1
    (lower_rank hs hb hk hv.measured) hm hc.le

end BoundaryDomains.Bounds.Capacity
