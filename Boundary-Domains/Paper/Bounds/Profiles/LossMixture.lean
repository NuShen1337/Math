import Paper.Bounds.Profiles.LossBounds
import Theoretical.Inverse.Orders.RationalMix
import Theoretical.Inverse.Orders.BlockCounts

/-! # Direct sums average all three coordinates on the same table -/

noncomputable section
namespace BoundaryDomains.Bounds.Loss

open Filter Topology Matrix Plateau
open scoped Classical Matrix.Norms.L2Operator

variable {V : Type*} [Fintype V] {E : V → V → Prop}
  {d n k l : ℕ} {z t s b : ℝ} {P : Table V d} {Q : Table V n}

theorem mixed_price (E : V → V → Prop) (hd : 0 < d) (hn : 0 < n)
    (hk : 0 < k) (ht : t = (k:ℝ)/(k+l:ℝ)) (P : Table V d) (Q : Table V n) :
    price E (mixture k l P Q) = t*price E P + (1-t)*price E Q := by
  rw [price,price,price,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold mixture
  rw [← map_mul,Prod.mk_mul_mk,← amplify_mul,← amplify_mul,Program.pair_rank,
    ← Factor.repeat_eq,← Factor.repeat_eq,Factor.repeat_rank,Factor.repeat_rank,
    Nat.cast_add,Nat.cast_mul,Nat.cast_mul (Q e.1 * Q e.2).rank]
  exact mixture_ratio hd hn hk ht _ _

theorem mixed_error (E : V → V → Prop) (hd : 0 < d) (hn : 0 < n)
    (hk : 0 < k) (ht : t = (k:ℝ)/(k+l:ℝ)) (P : Table V d) (Q : Table V n) :
    traceError E (mixture k l P Q) = t*traceError E P + (1-t)*traceError E Q := by
  simp only [← total_error,expense,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => mixture_overlap hd hn hk ht P Q e

theorem weighted_pair (hk : 0 < k) (ht : t = (k:ℝ)/(k+l:ℝ))
    {x y : Profile} (hx : x ∈ finiteProfiles E) (hy : y ∈ finiteProfiles E) :
    t • x + (1-t) • y ∈ finiteProfiles E := by
  obtain ⟨d,hd,P,hp,rfl⟩ := hx
  obtain ⟨n,hn,Q,hq,rfl⟩ := hy
  refine ⟨_,mixture_dimension hd hn hk l,_,mixture_proj k l hp hq,?_⟩
  exact Prod.ext (Prod.ext (mixture_score hd hn hk ht hp hq) (mixed_price E hd hn hk ht P Q))
    (mixed_error E hd hn hk ht P Q)

theorem ratio_set (ht : 0 ≤ t) (hu : t ≤ 1) :
    t ∈ closure {x : ℝ | ∃ k l : ℕ, 0 < k ∧ x = (k:ℝ)/(k+l:ℝ)} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have h : max 0 (t-ε) < min 1 (t+ε) := by
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    constructor <;> constructor <;> linarith
  obtain ⟨k,l,hk,_,ha,hb⟩ := rational_fraction (le_max_left _ _) h (min_le_left _ _)
  refine ⟨_,⟨k,l,hk,rfl⟩,?_⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(le_max_right _ _).trans_lt ha,hb.trans_le (min_le_right _ _)]

theorem convex_profiles (E : V → V → Prop) : Convex ℝ (closure (finiteProfiles E)) := by
  intro x hx y hy t u ht hu he
  rw [show u = 1-t by linarith]
  let f (r : ℝ) := r • x + (1-r) • y
  have hf : Continuous f := by unfold f; fun_prop
  have h : Set.MapsTo f {r : ℝ | ∃ k l : ℕ, 0 < k ∧ r = (k:ℝ)/(k+l:ℝ)}
      (closure (finiteProfiles E)) := by
    rintro r ⟨k,l,hk,hr⟩
    let g (p : Profile × Profile) := r • p.1 + (1-r) • p.2
    have hg : Set.MapsTo g (finiteProfiles E ×ˢ finiteProfiles E) (finiteProfiles E) :=
      fun _ hxy => weighted_pair hk hr hxy.1 hxy.2
    apply hg.closure (show Continuous g by unfold g; fun_prop) (x:=(x,y))
    rw [closure_prod_eq]
    exact ⟨hx,hy⟩
  have ha := h.closure hf (ratio_set ht (by linarith))
  rwa [closure_closure] at ha

theorem region_convex (E : V → V → Prop) : Convex ℝ (region E) := by
  intro x hx y hy a b ha hb he
  have h := convex_profiles E (x:=(x,0)) (y:=(y,0)) hx hy ha hb he
  change (a • x + b • y,a • (0:ℝ) + b • (0:ℝ)) ∈ closure (finiteProfiles E) at h
  rw [smul_zero,smul_zero,zero_add] at h
  exact h

end BoundaryDomains.Bounds.Loss
