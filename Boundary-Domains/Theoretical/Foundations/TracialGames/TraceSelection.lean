import Theoretical.Foundations.TracialGames.CentralResolution

/-! # Choosing a central block by its normalized trace -/

noncomputable section
namespace BoundaryDomains.Effective

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

open Saturation

variable {m n d k : ℕ} {A : StarSubalgebra ℂ (Square d)} {G : Arena m n}

theorem FiniteTrace.choose_projection (τ : FiniteTrace A) (Y : A) :
    ∃ P : Square d, IsProjection P ∧ 0 < P.rank ∧ (∀ X : A, Commute P X.val) ∧
      (P * Y.val).trace.re ≤ (P.rank : ℝ) * (τ.value Y).re := by
  obtain ⟨D,hd,hc,ht⟩ := τ.density
  obtain ⟨s,P,hs,hp⟩ := finite_spectral_resolution hd D.property hc
  have resolution (X : A) :
      (∑ r ∈ s, r * (P r * X.val).trace.re) = (τ.value X).re := by
    rw [← ht,hs,Matrix.sum_mul,trace_sum,Complex.re_sum]
    apply sum_congr rfl
    intro r _
    rw [Matrix.smul_mul,trace_smul]
    simp
  have htP (r : ℝ) :
      (τ.value ⟨P r,(hp r).1⟩).re = r * ((P r).rank:ℝ) := by
    rw [← ht]
    change (D.val * P r).trace.re = _
    rw [(hp r).2.2.2,trace_smul,(hp r).2.1.trace_eq_rank]
    simp
  have hw (r : ℝ) : 0 ≤ r * ((P r).rank:ℝ) := by
    rw [← htP]
    let Q : A := ⟨P r,(hp r).1⟩
    have eq : star Q * Q = Q := by
      apply Subtype.ext
      change (P r)ᴴ * P r = P r
      rw [(hp r).2.1.hermitian,(hp r).2.1.idem]
    have hq := τ.positive Q
    rw [eq] at hq
    exact hq
  have total : ∑ r ∈ s, r * ((P r).rank:ℝ) = 1 := by
    have he := resolution 1
    rw [τ.unit,Complex.one_re] at he
    refine Eq.trans (sum_congr rfl ?_) he
    intro r _
    change r * ((P r).rank:ℝ) = r * (P r * 1).trace.re
    rw [Matrix.mul_one,(hp r).2.1.trace_eq_rank]
    simp
  have exists_pos : ∃ r ∈ s, 0 < r * ((P r).rank:ℝ) := by
    by_contra! hn
    have hu := sum_nonpos hn
    rw [total] at hu
    exact one_pos.not_ge hu
  by_contra hn
  have strict (r : ℝ) (hr : 0 < r * ((P r).rank:ℝ)) :
      r * ((P r).rank:ℝ) * (τ.value Y).re < r * (P r * Y.val).trace.re := by
    have pos : 0 < r := pos_of_mul_pos_left hr (by positivity)
    have hk : 0 < (P r).rank := by
      exact_mod_cast pos_of_mul_pos_right hr pos.le
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left (lt_of_not_ge fun h =>
      hn ⟨P r,(hp r).2.1,hk,(hp r).2.2.1,h⟩) pos
  have weak (r : ℝ) (_ : r ∈ s) :
      r * ((P r).rank:ℝ) * (τ.value Y).re ≤ r * (P r * Y.val).trace.re := by
    rcases (hw r).eq_or_lt with h|h
    · rcases mul_eq_zero.mp h.symm with e|e
      · simp [e]
      · have hk : (P r).rank = 0 := by exact_mod_cast e
        have hz : P r = 0 := by
          by_contra hn'
          exact (positive_rank_of_ne_zero hn').ne' hk
        simp [hz]
    · exact (strict r h).le
  obtain ⟨r,hr,hm⟩ := exists_pos
  have hlt := sum_lt_sum weak ⟨r,hr,strict r hm⟩
  rw [← sum_mul,total,one_mul,resolution] at hlt
  exact hlt.false

end BoundaryDomains.Effective
