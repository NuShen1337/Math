import Theoretical.Inverse.SpectralCuts.GramCuts

/-! # Recovering right support and cut projections from the Gram element -/

noncomputable section
namespace BoundaryDomains.Tracial

open scoped Classical

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}

theorem FiniteFactor.gram_fixes (F : FiniteFactor τ) {X S : R}
    (h : star X * X * S = star X * X) : X*S = X := by
  have hz : star X * (X*S - X) = 0 := by rw [mul_sub,← mul_assoc,h,sub_self]
  have he : star (X*S-X) * (X*S-X) = 0 := by
    rw [star_sub,star_mul,sub_mul,mul_assoc,hz,mul_zero,sub_zero]
  have h0 := F.normalized 0
  rw [map_zero] at h0
  exact sub_eq_zero.mp ((F.faithful _).mp (by rw [squareTwo,he,h0,Complex.zero_re]))

theorem FiniteFactor.square_supports (F : FiniteFactor τ) (X : R) :
    ∃ S, IsStarProjection S ∧ X*S = X ∧ (∀ Y, X*Y = 0 → S*Y = 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ Y, IsStarProjection (Y*X) ∧ (τ S).re < (τ (Y*X)).re + ε := by
  have hg : star X * X ∈ squareCone R := AddSubmonoid.subset_closure ⟨X,rfl⟩
  obtain ⟨S,hS,hx,hk,hh⟩ := F.gram_cuts hg
  refine ⟨S,hS,F.gram_fixes hx,fun Y hY => hk Y ?_,?_⟩
  · rw [mul_assoc,hY,mul_zero]
  · intro ε hε
    obtain ⟨Z,hz,ht⟩ := hh ε hε
    exact ⟨Z*star X,by rw [mul_assoc];exact hz,by rw [mul_assoc];exact ht⟩

end BoundaryDomains.Tracial
