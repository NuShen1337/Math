import Theoretical.Inverse.Shared.SharedEval
import Theoretical.Inverse.Orders.Cover
import Theoretical.Foundations.RankObstruction.MetricTriangle

/-! # Compression to the part of the spectrum with negative sign -/

noncomputable section
namespace BoundaryDomains.Program

open Matrix Finset Filter Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {V J : Type} {d n : ℕ} {F : Coeff} {x : ℝ} {A B : Square d}

open Forms

/-- Adding the complementary projection turns strict negativity on the
chosen coordinates into positive definiteness on the whole space. -/
theorem negative_rank (U : Frame d) (z : Fin d → ℝ) (hB : B.PosSemidef)
    (s : Finset (Fin d)) (hz : ∀ k ∈ s, z k < 0) :
    s.card ≤ (resolve U z - B).rank := by
  let p : Fin d → ℝ := fun k => if k ∈ s then 1 else 0
  let P := resolve U p
  have hp : Pᴴ = P := resolve_star _ _
  have hc : (1-P).rank + s.card = d := by
    rw [← resolve_one U,show P = resolve U p from rfl,resolve_sub,resolve_rank]
    have he : (univ.filter fun k => 1 - p k ≠ 0) = sᶜ := by
      ext k
      by_cases h : k ∈ s <;> simp [p,h]
    rw [he,card_compl_add_card,Fintype.card_fin]
  have hd : (1-P - P * resolve U z * P).PosDef := by
    unfold P
    rw [← resolve_one U,resolve_sub,resolve_mul,resolve_mul,resolve_sub]
    apply resolve_posDef
    intro k
    by_cases h : k ∈ s
    · simpa [p,h] using hz k h
    · simp [p,h]
  have hm := hd.add_posSemidef (hB.conjTranspose_mul_mul_same P)
  rw [hp,show 1-P - P * resolve U z * P + P * B * P =
    1-P + -(P * (resolve U z-B) * P) by
      rw [Matrix.mul_sub,Matrix.sub_mul]; abel] at hm
  have hu := rank_add_bound (1-P) (-(P * (resolve U z-B) * P))
  rw [rank_of_isUnit _ hm.isUnit,Fintype.card_fin,RankCost.neg] at hu
  have hl := (rank_mul_le_left (P * (resolve U z-B)) P).trans
    (rank_mul_le_right P (resolve U z-B))
  omega

theorem trace_above (U : Frame d) (z : Fin d → ℝ) (hz : ∀ k, 0 ≤ z k)
    (a : IntervalTest) (ha : Isolates a x) (hB : B.PosSemidef)
    (hl : ∀ k, a.lo ≤ z k) :
    x * d ≤ (resolve U z).trace.re +
      x * (resolve U (fun k => Polynomial.aeval (z k) a.poly) - B).rank := by
  let s := univ.filter (fun k => z k < x)
  have hn := negative_rank U (fun k => Polynomial.aeval (z k) a.poly) hB s
    (fun k hk => ha.neg _ (hl k) (mem_filter.mp hk).2)
  have hx : 0 < x := lt_trans (by exact_mod_cast ha.left) ha.inside.1
  have hr : x * s.card ≤ x * (resolve U (fun k => Polynomial.aeval (z k) a.poly) - B).rank :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hx.le
  refine le_trans ?_ (add_le_add le_rfl hr)
  rw [resolve_trace,← sum_boole,mul_sum,← sum_add_distrib,
    show x * d = ∑ _ : Fin d, x by simp [mul_comm]]
  refine sum_le_sum fun k _ => ?_
  by_cases h : z k < x
  · simp [h,hz]
  · simpa [s,h] using le_of_not_gt h

end BoundaryDomains.Program
