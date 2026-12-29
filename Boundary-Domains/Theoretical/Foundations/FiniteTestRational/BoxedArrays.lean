import Theoretical.Foundations.FiniteTestRational.NumeratorArrays

/-! # Recovering every integral table in the denominator box -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem flatten (b : ℕ) (f : Fin n → Fin d → Fin d → ℤ)
    (hf : ∀ v i j, |f v i j| ≤ (b:ℤ)) :
    ∃ c, c < arrayLimit n d b ∧ ∀ (v : Fin n) (i j : Fin d), signedDigit b c (cell d v i j) = f v i j := by
  let e : Fin n × Fin d × Fin d ≃ Fin (n*(d*d)) :=
    ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv
  let g (w : Fin (n*(d*d))) := f (e.symm w).1 (e.symm w).2.1 (e.symm w).2.2
  obtain ⟨c,hc,he⟩ := signed_array b g (fun _ => hf _ _ _)
  refine ⟨c,hc,fun v i j => ?_⟩
  have hu := he (e (v,i,j))
  simp only [g,e.symm_apply_apply] at hu
  exact hu

theorem arrays_complete {b : ℕ} (U : Fin n → IntBlock d) (h : Boxed b U) :
    ∃ r < arrayLimit n d b, ∃ s < arrayLimit n d b, arrayAt n d b r s = U := by
  obtain ⟨r,hr,hx⟩ := flatten b (fun v i j => (U v i j).re) (fun v i j => (h v i j).1)
  obtain ⟨s,hs,hy⟩ := flatten b (fun v i j => (U v i j).im) (fun v i j => (h v i j).2)
  refine ⟨r,hr,s,hs,?_⟩
  funext v
  ext i j
  · exact hx v i j
  · exact hy v i j

end BoundaryDomains.FiniteTest
