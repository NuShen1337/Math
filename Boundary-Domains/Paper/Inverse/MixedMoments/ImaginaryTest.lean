import Paper.Inverse.MixedMoments.ImaginarySource

/-! # The imaginary-part extension commutes with both of the new witnesses -/

noncomputable section
namespace BoundaryDomains.Moment

open scoped Classical

open Tracial Program Filter

variable {ι : Type*} {w : Ultrafilter ℕ} {ε : ℚ}

theorem imaginary_test (hw : (w:Filter ℕ) ≤ atTop) {X : ι → Product w}
    (hX : ∀ i, X i ∈ unitary (Product w)) (h : Expr ι) (hε : 0 < ε) :
    ∃ (t : ℚ) (N : ℕ) (Y : Option ι ⊕ Bool → Product w),
      ‖((tau w (polynomial X h)).im:ℂ) - (t:ℂ)‖ < (ε:ℝ)/3 ∧ 0 < N ∧
      (∀ i, Y i ∈ unitary (Product w)) ∧ (∀ i, Y (.inl (some i)) = X i) ∧
      Y (.inl none) = algebraMap ℂ _ Complex.I ∧
      ∀ j, polynomial Y (centralTests N t ε h j) = 0 := by
  let A : Option ι → Product w := fun i => i.elim (algebraMap ℂ _ Complex.I) X
  have ha : ∀ i, A i ∈ unitary (Product w) := by
    rintro (_|i)
    · exact (scalar_i _).1
    · exact hX i
  obtain ⟨h₁,h₂⟩ := imaginary_read A rfl h
  obtain ⟨t,N,Y,ht,hN,hy,he,hr⟩ := source_test hw ha (imaginary h) h₁ hε
  rw [h₂] at ht
  have hj : Y (.inl none) = algebraMap ℂ _ Complex.I := congrFun he none
  refine ⟨t,N,Y,ht,hN,hy,fun i => congrFun he (some i),hj,?_⟩
  rintro (_|(_|i))
  · exact hr
  · simp only [centralTests,polynomial,hj,(scalar_i w).2,Rat.cast_one,map_one,neg_add_cancel]
  · simp only [centralTests,polynomial,hj,Rat.cast_neg,Rat.cast_one,map_neg,map_one,neg_one_mul,
      Algebra.commutes Complex.I (Y i),add_neg_cancel]

end BoundaryDomains.Moment
