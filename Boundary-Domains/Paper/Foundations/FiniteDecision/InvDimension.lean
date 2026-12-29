import Paper.Foundations.FiniteDecision.InvImage

/-! # The real and complex perfect-order spectra of the reduction -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Program Compiler Short
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable [Fintype W] {H : SimpleGraph W} {q : J → Clause V}

theorem threshold_orders
    (hs : t ≤ soft .complex H.Adj → Solvable q)
    (hl : Solvable q → t ≤ optimum .complex H.Adj 11 0)
    (hr : ∀ F, F = .real ∨ F = .complex → ∀ d, 0 < d → t ≤ optimum F H.Adj d 0 →
      ∃ m, 0 < m ∧ d = 11*m ∧ HasModel F (presentation q) m)
    (hd : 0 < d) :
    (t ≤ optimum .complex H.Adj d 0 ↔ Solvable q ∧ 11 ∣ d) ∧
      (t ≤ optimum .real H.Adj d 0 ↔ Solvable q ∧ 22 ∣ d) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h
    obtain ⟨m,_,hm,_⟩ := hr .complex (Or.inr rfl) d hd h
    exact ⟨hs (h.trans (strict_at_most_soft hd)),m,hm⟩
  · rintro ⟨h,hdiv⟩
    exact (hl h).trans (optimum_multiple _ _ le_rfl (by decide) hd hdiv)
  · intro h
    obtain ⟨m,_,hm,he⟩ := hr .real (Or.inl rfl) d hd h
    obtain ⟨k,hk⟩ := even_model he
    exact ⟨hs (h.trans ((real_le_complex d).trans (strict_at_most_soft hd))),
      k,by rw [hm,hk];ring⟩
  · rintro ⟨h,hdiv⟩
    exact (order_real (hl h)).trans (optimum_multiple _ _ le_rfl (by decide) hd hdiv)

end BoundaryDomains.FiniteTest
