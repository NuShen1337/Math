import Theoretical.Foundations.FiniteDecision.TraceCharacter

/-! # Scalar images of commuting unitary coordinates -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

open Tracial

variable {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] {τ : R → ℂ}
  {X : V → R}

omit [Algebra ℂ R] in
theorem inverse_commutes {A B : R} (h : Commute A B) (hb : B ∈ unitary R) :
    Commute A (star B) := by
  calc
    A * star B = (star B*B)*(A*star B) := by rw [hb.1,one_mul]
    _ = star B * (B*A) * star B := by simp only [mul_assoc]
    _ = star B * A := by rw [← h.eq,mul_assoc,mul_assoc,hb.2,mul_one]

theorem coordinates_commute (hu : ∀ i, X i ∈ unitary R)
    (hc : ∀ i j, Commute (X i) (X j)) :
    IsMulCommutative (Algebra.adjoin ℂ (Set.range X ∪ Set.range (star ∘ X))) := by
  apply Algebra.isMulCommutative_adjoin
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩) _ (⟨j,rfl⟩|⟨j,rfl⟩) _
  · exact hc i j
  · exact inverse_commutes (hc i j) (hu j)
  · exact (inverse_commutes (hc j i) (hu i)).symm
  · exact (hc i j).star_star

theorem inverse_scalars (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (he : a*b = 1) : ‖a‖ = 1 ∧ b = star a := by
  have hn : ‖a‖ = 1 := ha.antisymm (by
    have h := le_of_eq (congrArg norm he).symm
    rw [norm_one,norm_mul] at h
    exact h.trans (mul_le_of_le_one_right (norm_nonneg _) hb))
  have hh : a*star a = 1 := by
    rw [Complex.star_def,Complex.mul_conj,← Complex.sq_norm,hn]
    norm_num
  exact ⟨hn,mul_left_cancel₀ (left_ne_zero_of_mul_eq_one he) (he.trans hh.symm)⟩

theorem factor_coordinates (h : FiniteFactor τ) (hu : ∀ i, X i ∈ unitary R)
    (hc : ∀ i j, Commute (X i) (X j)) :
    ∃ (S : Subalgebra ℂ R) (χ : S →ₐ[ℂ] ℂ) (u v : V → S),
      ∀ i, (u i : R) = X i ∧ (v i : R) = star (X i) ∧
        ‖χ (u i)‖ = 1 ∧ χ (v i) = star (χ (u i)) := by
  let S := Algebra.adjoin ℂ (Set.range X ∪ Set.range (star ∘ X))
  have : IsMulCommutative S := coordinates_commute hu hc
  let u (i : V) : S := ⟨X i, Algebra.subset_adjoin (Or.inl ⟨i,rfl⟩)⟩
  let v (i : V) : S := ⟨star (X i), Algebra.subset_adjoin (Or.inr ⟨i,rfl⟩)⟩
  obtain ⟨χ,hχ⟩ := trace_character h S
  refine ⟨S,χ,u,v,fun i => ⟨rfl,rfl,inverse_scalars _ _ (hχ _ (hu i))
    (hχ _ (Unitary.star_mem (hu i))) ?_⟩⟩
  exact (map_mul χ _ _).symm.trans ((congrArg χ (show u i * v i = 1 from
    Subtype.ext (hu i).2)).trans (map_one χ))

end BoundaryDomains.FiniteTest
