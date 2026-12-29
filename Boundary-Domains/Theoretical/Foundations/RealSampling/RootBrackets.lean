import Statement.Foundations.RealSampling.SamplePairs
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Real.Lemmas

/-! # A simple real root persists under small changes of coefficients -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Finset Filter Topology
open scoped Classical ComplexOrder

open Polynomial

variable {A B : SamplePair} {S : Subring SamplePair} {x : ℝ}

theorem bracket_real_zero (p : Polynomial ℝ) (hp : p.eval x = 0)
    (hd : p.derivative.eval x ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ p.eval (x-r) * p.eval (x+r) < 0 := by
  obtain ⟨q,rfl⟩ := (dvd_iff_isRoot (a := x)).mpr hp
  have hq : q.eval x ≠ 0 := by simpa [derivative_mul] using hd
  have hc : Continuous (fun r => q.eval (x-r) * q.eval (x+r)) := by fun_prop
  have ht : ∀ᶠ r in 𝓝 (0:ℝ), 0 < q.eval (x-r) * q.eval (x+r) :=
    hc.continuousAt.eventually (lt_mem_nhds (by simpa using mul_self_pos.mpr hq))
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp ht
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hδ he)
  obtain ⟨hd',he'⟩ := lt_min_iff.mp hr'
  have hy := h (y := r) (by rwa [Real.dist_eq,sub_zero,abs_of_pos hr])
  refine ⟨r,hr,he',?_⟩
  simp only [eval_mul,eval_sub,eval_X,eval_C,sub_right_comm x r x,sub_self,zero_sub,add_sub_cancel_left]
  rw [mul_mul_mul_comm]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hr) hr) hy

theorem algebraic_real_root {p : Polynomial SampleReal} (hp : p ≠ 0)
    (hx : aeval x p = 0) : x ∈ algebraicClosure ℚ ℝ := by
  have hi : IsAlgebraic SampleReal x := ⟨p,hp,hx⟩
  exact mem_algebraicClosure_iff.mpr (hi.restrictScalars ℚ)

theorem bracket_sample {p : Polynomial SampleReal} {r : ℝ} (hr : 0 < r)
    (hn : (aeval (x-r) p) * (aeval (x+r) p) < 0) :
    ∃ y : SampleReal, y ∈ p.roots ∧ dist (y:ℝ) x ≤ r := by
  have hp : p ≠ 0 := by rintro rfl; simp at hn
  have hl : x-r ≤ x+r := by linarith
  have hc := (p.continuous_aeval (A := ℝ)).continuousOn (s := Set.Icc (x-r) (x+r))
  have hroot : (0:ℝ) ∈ (fun t : ℝ => aeval t p) '' Set.Icc (x-r) (x+r) := by
    rcases mul_neg_iff.mp hn with h | h
    · exact intermediate_value_Icc' hl hc ⟨h.2.le,h.1.le⟩
    exact intermediate_value_Icc hl hc ⟨h.1.le,h.2.le⟩
  obtain ⟨y,⟨hy,hy'⟩,he⟩ := hroot
  let z : SampleReal := ⟨y,algebraic_real_root hp he⟩
  refine ⟨z,(mem_roots hp).mpr ?_,?_⟩
  · apply (algebraMap SampleReal ℝ).injective
    rw [map_zero,← eval₂_at_apply]
    exact he
  · change dist y x ≤ r
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith

end BoundaryDomains.FiniteTest
