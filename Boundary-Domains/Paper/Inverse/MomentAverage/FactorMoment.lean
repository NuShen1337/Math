import Theoretical.Inverse.MomentAverage.FactorExpression
import Theoretical.Inverse.MomentAverage.FactorMean
import Paper.Inverse.MixedMoments.PolynomialCharge

/-! # Mixed moments in an arbitrary finite factor and the resulting finite estimate -/

noncomputable section
namespace BoundaryDomains.Moment

open Finset Filter Topology
open scoped Classical ComplexOrder

open Tracial Program RankRing

variable {ι κ R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ} {t ε : ℚ}

theorem factor_center (F : FiniteFactor τ) {H : R} (hH : star H = H) (hε : 0 < ε) :
    ∃ t : ℚ, ‖τ H - (t:ℂ)‖ < (ε:ℝ)/3 := by
  have hx : star (τ H) = τ H := (F.adjoint H).symm.trans (congrArg (τ) hH)
  have he : ((τ H).re : ℂ) = τ H := by
    apply Complex.ext
    · rfl
    · have hi := congrArg Complex.im hx
      simp only [Complex.star_def,Complex.conj_im] at hi
      rw [Complex.ofReal_im]
      linarith
  obtain ⟨t,h₁,h₂⟩ := exists_rat_btwn
    (show (τ H).re < (τ H).re + (ε:ℝ)/3 from lt_add_of_pos_right _ (by positivity))
  refine ⟨t,?_⟩
  rw [← he,← Complex.ofReal_ratCast,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_neg (sub_neg.mpr h₁)]
  linarith

theorem factor_mixed_test (F : FiniteFactor τ) {X : ι → R}
    (hX : ∀ i, X i ∈ unitary (R)) (h : Expr ι)
    (hH : star (ringValue (algebraMap ℂ R) X h) = ringValue (algebraMap ℂ R) X h) (hε : 0 < ε)
    (ht : ‖τ (ringValue (algebraMap ℂ R) X h) - (t:ℂ)‖ ≤ (ε:ℝ)/3) :
    ∃ (N : ℕ) (Y : ι ⊕ Bool → R), 0 < N ∧
      (∀ i, Y i ∈ unitary (R)) ∧ Y ∘ Sum.inl = X ∧
      ringValue (algebraMap ℂ R) Y (test N t ε h) = 0 ∧
      ∀ (d : ℕ) [NeZero d] (A : Table (ι ⊕ Bool) d), Feasible .complex A →
        ‖mean (eval (A ∘ Sum.inl) h) - (t:ℂ)‖ ≤ (ε:ℝ) +
          (weight h + ‖(t:ℂ)‖ + (ε:ℝ)) * ((eval A (test N t ε h)).rank / (d:ℝ)) := by
  obtain ⟨N,W,V,hN,hW,hV,hr⟩ := F.mean_witness hH hε ht
  refine ⟨N,extend X W V,hN,?_,rfl,?_,fun _ _ _ ha => finite_trace_test hN hε h ha⟩
  · rintro (i|(_|_))
    · exact hX i
    · exact hW
    · exact hV
  · rw [ring_test]
    exact hr

theorem factor_source_test (F : FiniteFactor τ) {X : ι → R}
    (hX : ∀ i, X i ∈ unitary (R)) (h : Expr ι)
    (hH : star (ringValue (algebraMap ℂ R) X h) = ringValue (algebraMap ℂ R) X h) (hε : 0 < ε) :
    ∃ (t : ℚ) (N : ℕ) (Y : ι ⊕ Bool → R), ‖τ (ringValue (algebraMap ℂ R) X h) - (t:ℂ)‖ < (ε:ℝ)/3 ∧
      0 < N ∧ (∀ i, Y i ∈ unitary (R)) ∧ Y ∘ Sum.inl = X ∧
      ringValue (algebraMap ℂ R) Y (test N t ε h) = 0 := by
  obtain ⟨t,ht⟩ := factor_center F hH hε
  obtain ⟨N,Y,hN,hy,he,hr,_⟩ := factor_mixed_test F hX h hH hε ht.le
  exact ⟨t,N,Y,ht,hN,hy,he,hr⟩

end BoundaryDomains.Moment
