import Paper.Inverse.TraceAlgebra.TraceClass
import Paper.Inverse.TraceAlgebra.ProductLifts
import Paper.Inverse.Limits.ProductMinimum

/-! # Characterizing the right support in the quotient by its right annihilator -/

noncomputable section
namespace BoundaryDomains.Tracial

open Filter Topology Matrix Program
open scoped Matrix.Norms.L2Operator
variable {V J : Type*} {ω : Filter ℕ}

theorem Supports.le {A P Q : Product ω} (h : Supports A P) (hq : A*Q = A) :
    P*Q = P := by
  have h₁ := h.2.2.2 (1-Q) (by rw [mul_sub,mul_one,hq,sub_self])
  rwa [mul_sub,mul_one,sub_eq_zero,eq_comm] at h₁

theorem Supports.unique {A P Q : Product ω} (hp : Supports A P) (hq : Supports A Q) :
    P = Q := by
  have h := congrArg star (hp.le hq.2.2.1)
  rw [star_mul,hp.1,hq.1,hq.le hp.2.2.1] at h
  exact h.symm

theorem projection_image {P : SeqMat} (ω : Filter ℕ) (hp : ∀ n, IsProjection (P.val n)) :
    star (quotient ω P) = quotient ω P ∧ quotient ω P * quotient ω P = quotient ω P := by
  rw [quotient_star,← map_mul]
  exact ⟨congrArg _ (Subtype.ext (funext fun n => (hp n).hermitian)),
    congrArg _ (Subtype.ext (funext fun n => (hp n).idem))⟩

theorem image_fix (A P : SeqMat) :
    quotient ω A * quotient ω P = quotient ω A ↔
    Tendsto (fun n => hsSquare (A.val n * (1-P.val n))) ω (𝓝 0) := by
  have h : quotient ω (A*(1-P)) = 0 ↔ quotient ω A * quotient ω P = quotient ω A := by
    rw [map_mul,map_sub,map_one,mul_sub,mul_one,sub_eq_zero,eq_comm]
  rw [← h,quotient_zero]
  rfl

theorem support_iff (A P : SeqMat) (hp : ∀ n, IsProjection (P.val n)) :
    Supports (quotient ω A) (quotient ω P) ↔ RightSupport ω A.val P.val := by
  constructor
  · rintro ⟨_,_,h,hh⟩
    refine ⟨hp,(image_fix _ _).mp h,?_⟩
    intro B hb he
    let D : SeqMat := ⟨B,hb⟩
    have hd : quotient ω A * quotient ω D = 0 := by
      rw [← map_mul,quotient_zero]
      exact he
    have hx := hh _ hd
    rw [← map_mul,quotient_zero] at hx
    exact hx
  · intro h
    obtain ⟨h₁,h₂⟩ := projection_image ω hp
    refine ⟨h₁,h₂,(image_fix _ _).mpr h.supported,?_⟩
    intro B
    obtain ⟨D,rfl⟩ := quotient_onto _ B
    rw [← map_mul,← map_mul,quotient_zero,quotient_zero]
    exact h.minimal D.val (bounded_norm D)

theorem trace_square_limit (w : Ultrafilter ℕ) (A : SeqMat) :
    Tendsto (fun n => hsSquare (A.val n)) (w : Filter ℕ)
      (𝓝 (tau w (star (quotient w A) * quotient w A)).re) := by
  rw [quotient_star,← map_mul]
  apply ((Complex.continuous_re.tendsto _).comp (tau_limit w (star A * A))).congr
  intro n
  change (mean ((A.val n)ᴴ * A.val n)).re = _
  rw [mean,← Complex.ofReal_natCast,Complex.div_ofReal_re,hsSquare]

theorem faithful (w : Ultrafilter ℕ) (X : Product w) :
    (tau w (star X * X)).re = 0 ↔ X = 0 := by
  obtain ⟨A,rfl⟩ := quotient_onto _ X
  rw [quotient_zero,null]
  exact ⟨fun h => by rw [← h]; exact trace_square_limit w A,fun h => tendsto_nhds_unique
    (trace_square_limit w A) h⟩

theorem rank_limit (w : Ultrafilter ℕ) (P : SeqMat) (hp : ∀ n, IsProjection (P.val n)) :
    Tendsto (fun n => ((P.val n).rank:ℝ)/n) (w : Filter ℕ) (𝓝 (tau w (quotient w P)).re) := by
  obtain ⟨h₁,h₂⟩ := projection_image w hp
  have h := trace_square_limit w P
  rw [h₁,h₂] at h
  simp_rw [fun n => hs_projection (hp n)] at h
  exact h

end BoundaryDomains.Tracial
