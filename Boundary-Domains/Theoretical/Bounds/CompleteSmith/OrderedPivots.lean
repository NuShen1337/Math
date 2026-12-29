import Theoretical.Bounds.CompleteSmith.UnitDiagonal
import Theoretical.Bounds.CompleteSmith.SquareIntegral
import Mathlib.Data.Fin.Tuple.Sort

/-! # Reordering the integral pivots by their local exponents -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open Finset Matrix Module
open scoped Classical Matrix
variable {d r p n : ℕ} {A : Block ℤ r d} {B : Block ℤ d r} {T : Block ℚ d d}

variable [Fact p.Prime]

theorem sorted_changes (p : ℕ) [Fact p.Prime] (D : Factors T.num r) :
    r ≤ d ∧ ∃ k : Fin r → ℤ, Monotone k ∧ ∃ U V : (Block ℤ_[p] d d)ˣ,
      U.val.map PadicInt.Coe.ringHom * T.map (Rat.castHom ℚ_[p]) *
        V.val.map PadicInt.Coe.ringHom = diagonal (localPower p ∘ extendExponents d k) := by
  let σ := Tuple.sort (exponent D p)
  obtain ⟨hr,U,V,h⟩ := square_integral D σ
  obtain ⟨X,Y,hxy⟩ := transfer_pivots p _ _ _ h
  let k := exponent D p ∘ σ
  let a := fun i => (extendPivots d (D.pivot ∘ σ) i : ℚ_[p]) / T.den
  have hc : ∀ i, ∃ u : ℤ_[p]ˣ, (u.val : ℚ_[p]) * a i =
      localPower p (extendExponents d k i) := by
    intro i
    by_cases hi : i.val < r
    · simpa only [a,extendPivots,extendExponents,dite_eq_left hi,Function.comp_apply,
        k,localPower,exponent] using
        normal_pivot p (D.nonzero (σ ⟨i.val,hi⟩)) T.den_ne_zero
    · exact ⟨1,by simp [a,extendPivots,extendExponents,hi,localPower]⟩
  obtain ⟨W,hw⟩ := correct_pivots X Y a _ hxy hc
  exact ⟨hr,k,Tuple.monotone_sort _,W,Y,hw⟩

end BoundaryDomains.Bounds.LocalIndex
