import Theoretical.Inverse.ImaginaryTrace.ScalarParts
import Paper.Inverse.MomentAverage.FactorMoment

/-! # The existing imaginary test works in every tracial finite factor -/

noncomputable section
namespace BoundaryDomains.Moment

open Filter Topology Program Tracial RankRing
open scoped Classical ComplexOrder

variable {ι κ R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
variable {X : ι → R} {ε t : ℚ}

theorem factor_imaginary_test (F : FiniteFactor τ)
    (hX : ∀ i, X i ∈ unitary R) (h : Expr ι) (hε : 0 < ε) :
    ∃ (t : ℚ) (N : ℕ) (Y : Option ι ⊕ Bool → R),
      ‖((τ (ringValue (algebraMap ℂ R) X h)).im:ℂ) - (t:ℂ)‖ < (ε:ℝ)/3 ∧ 0 < N ∧
      (∀ i, Y i ∈ unitary R) ∧ (∀ i, Y (.inl (some i)) = X i) ∧
      Y (.inl none) = algebraMap ℂ R Complex.I ∧
      (∀ i, Commute (Y (.inl none)) (Y i)) ∧
      ∀ j, ringValue (algebraMap ℂ R) Y (centralTests N t ε h j) = 0 := by
  let A : Option ι → R := fun i => i.elim (algebraMap ℂ R Complex.I) X
  have ha : ∀ i, A i ∈ unitary R := by
    rintro (_|i)
    · exact (factor_i F).1
    · exact hX i
  obtain ⟨h₁,h₂⟩ := factored_components F A rfl h true
  obtain ⟨t,N,Y,ht,hN,hy,he,hr⟩ := factor_source_test F ha (component h true) h₁ hε
  rw [h₂] at ht
  have hj : Y (.inl none) = algebraMap ℂ R Complex.I := congrFun he none
  refine ⟨t,N,Y,ht,hN,hy,fun i => congrFun he (some i),hj,
    fun i => by rw [hj]; exact Algebra.commutes _ _,?_⟩
  rintro (_|(_|i))
  · exact hr
  · simp only [centralTests,ringValue,hj,(factor_i F).2,Rat.cast_one,map_one,neg_add_cancel]
  · simp only [centralTests,ringValue,hj,Rat.cast_neg,Rat.cast_one,map_neg,map_one,neg_one_mul,
      Algebra.commutes Complex.I (Y i),add_neg_cancel]

end BoundaryDomains.Moment
