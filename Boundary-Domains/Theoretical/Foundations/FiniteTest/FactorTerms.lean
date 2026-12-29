import Theoretical.Foundations.FiniteTest.GapFactor

/-! # Choosing the edge factors simultaneously -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem edge_factors {T : Graph} {P : Table (Fin T.n) d}
    (hp : Fits F T.G.Adj z P) (hz : 0 ≤ z) :
    ∃ L : Fin T.n → Fin T.n → Square d, ∀ a b, T.G.Adj a b →
      (P a * P b)ᴴ * (P a * P b) + (L a b)ᴴ * L a b =
        algebraMap ℝ (Square d) (z^2) := by
  have h (a b : Fin T.n) : ∃ L : Square d, T.G.Adj a b →
      (P a * P b)ᴴ * (P a * P b) + Lᴴ * L = algebraMap ℝ (Square d) (z^2) := by
    by_cases he : T.G.Adj a b
    · obtain ⟨L,hL⟩ := (factor_norm _ hz).mp (hp.edge a b he)
      exact ⟨L,fun _ => hL⟩
    · exact ⟨0,fun h => (he h).elim⟩
  choose L hL using h
  exact ⟨L,hL⟩

end BoundaryDomains.FiniteTest
