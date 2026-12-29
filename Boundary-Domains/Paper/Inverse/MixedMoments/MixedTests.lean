import Paper.Inverse.MixedMoments.QuotientTest
import Paper.Inverse.MixedMoments.SourceCenter
import Paper.Inverse.MixedMoments.QuotientWitness
import Paper.Inverse.MixedMoments.PolynomialCharge

/-! # A simultaneous exact source extension and a uniform finite trace estimate -/

noncomputable section
namespace BoundaryDomains.Moment

open scoped Classical

open Tracial Program Filter

variable {ι : Type*} {w : Ultrafilter ℕ} {t ε : ℚ}

theorem mixed_test (hw : (w:Filter ℕ) ≤ atTop) {X : ι → Product w}
    (hX : ∀ i, X i ∈ unitary (Product w)) (h : Expr ι)
    (hH : star (polynomial X h) = polynomial X h) (hε : 0 < ε)
    (ht : ‖tau w (polynomial X h) - (t:ℂ)‖ ≤ (ε:ℝ)/3) :
    ∃ (N : ℕ) (Y : ι ⊕ Bool → Product w), 0 < N ∧
      (∀ i, Y i ∈ unitary (Product w)) ∧ Y ∘ Sum.inl = X ∧
      polynomial Y (test N t ε h) = 0 ∧
      ∀ (d : ℕ) [NeZero d] (A : Table (ι ⊕ Bool) d), Feasible .complex A →
        ‖mean (eval (A ∘ Sum.inl) h) - (t:ℂ)‖ ≤ (ε:ℝ) +
          (weight h + ‖(t:ℂ)‖ + (ε:ℝ)) * ((eval A (test N t ε h)).rank / (d:ℝ)) := by
  obtain ⟨N,W,V,hN,hW,hV,hr⟩ := source_witness hw hH hε ht
  refine ⟨N,extend X W V,hN,?_,rfl,?_,fun _ _ _ ha => finite_trace_test hN hε h ha⟩
  · rintro (i|(_|_))
    · exact hX i
    · exact hW
    · exact hV
  · rw [poly_test]
    exact hr

theorem source_test (hw : (w:Filter ℕ) ≤ atTop) {X : ι → Product w}
    (hX : ∀ i, X i ∈ unitary (Product w)) (h : Expr ι)
    (hH : star (polynomial X h) = polynomial X h) (hε : 0 < ε) :
    ∃ (t : ℚ) (N : ℕ) (Y : ι ⊕ Bool → Product w), ‖tau w (polynomial X h) - (t:ℂ)‖ < (ε:ℝ)/3 ∧
      0 < N ∧ (∀ i, Y i ∈ unitary (Product w)) ∧ Y ∘ Sum.inl = X ∧
      polynomial Y (test N t ε h) = 0 := by
  obtain ⟨t,ht⟩ := rational_center hH hε
  obtain ⟨N,Y,hN,hy,he,hr,_⟩ := mixed_test hw hX h hH hε ht.le
  exact ⟨t,N,Y,ht,hN,hy,he,hr⟩

end BoundaryDomains.Moment
