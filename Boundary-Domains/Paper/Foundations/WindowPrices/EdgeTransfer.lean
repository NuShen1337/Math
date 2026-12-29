import Theoretical.Foundations.WindowPrices.EdgeCardinal
import Paper.Foundations.Packing.GameTrace
import Theoretical.Foundations.Costs.Penalty

/-! # The exact number of edges and the cube-root loss at a fixed order -/

noncomputable section
namespace BoundaryDomains.Pricing

open Matrix Filter Topology Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {E : V → V → Prop} {d : ℕ}

theorem total_trace (he : ∀ x y, G.Adj x y ↔ E x y ∨ E y x)
    (ha : ∀ x y, E x y → ¬ E y x) {z : ℝ} {P : Table V d} {F : Coeff}
    (hd : 0 < d) (hp : Fits F G.Adj z P) :
    traceError E P ≤ (Nat.card G.edgeSet:ℝ) * z^2 := by
  let f : V × V → ℝ := fun p => (P p.1 * P p.2).trace.re
  let s := univ.filter (fun p : V × V => E p.1 p.2)
  have hsum : traceError E P = (∑ p ∈ s, f p)/d := by
    rw [traceError,sum_comm]
    unfold s
    rw [sum_filter,Fintype.sum_prod_type]
  have h : ∑ p ∈ s, f p ≤ ∑ _p ∈ s, (d:ℝ)*z^2 := by
    refine sum_le_sum fun p h => ?_
    exact hp.trace_window p.1 p.2 ((he _ _).mpr (.inl (mem_filter.mp h).2))
  rw [sum_const,nsmul_eq_mul,show s.card = Nat.card G.edgeSet from oriented_card he ha] at h
  rw [hsum,div_le_iff₀ (by positivity : 0 < (d:ℝ))]
  exact h.trans_eq (by ring)

theorem cube_repair (E : V → V → Prop) {P : Table V d} (hp : ∀ v, IsProjection (P v))
    {x : ℝ} (hx : 0 < x) (ht : traceError E P ≤ x) :
    ∃ Q : Table V d, Fits .complex E (x^(1/3:ℝ)) Q ∧
      score P - x^(1/3:ℝ) ≤ score Q := by
  let z := x^(1/3:ℝ)
  have hz : 0 < z := by unfold z; positivity
  have h : z^3 = x := by
    unfold z
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  obtain ⟨Q,hq,hr⟩ := trace_to_window E P hp hz
  refine ⟨Q,hq,(sub_le_sub_left ?_ _).trans hr⟩
  change traceError E P / z^2 ≤ z
  exact (div_le_iff₀ (by positivity : 0 < z^2)).mpr (ht.trans_eq (by rw [← h]; ring))

end BoundaryDomains.Pricing
