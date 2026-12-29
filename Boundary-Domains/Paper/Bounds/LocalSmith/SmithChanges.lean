import Theoretical.Bounds.LocalSmith.LocalTransport
import Theoretical.Bounds.LocalSmith.QuotientDepth

/-! # Pole and index formulas in any local Smith basis -/

noncomputable section
namespace BoundaryDomains.Bounds.LocalIndex

open scoped Classical

open Matrix Finset

variable {d p : ℕ} [Fact p.Prime]

theorem smith_changes (T : Block ℚ d d) (U V : (Block ℤ_[p] d d)ˣ)
    (k : Fin d → Option ℤ)
    (h : U.val.map PadicInt.Coe.ringHom * T.map (Rat.castHom ℚ_[p]) *
        V.val.map PadicInt.Coe.ringHom = diagonal (localPower p ∘ k)) :
    T.den.factorization p = univ.sup (depth ∘ k) ∧
      (inputs T p).index = p^(∑ i, depth (k i)) ∧ length T p = ∑ i, depth (k i) :=
  local_quotient (changed_kernel h) (changed_onto V k)

end BoundaryDomains.Bounds.LocalIndex
