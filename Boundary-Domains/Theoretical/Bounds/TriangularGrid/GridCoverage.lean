import Theoretical.Bounds.TriangularGrid.IntegerAccepted
import Theoretical.Bounds.TriangularGrid.CompleteDigits

/-! # Every feasible table has a successful triangular encoding -/

noncomputable section
namespace BoundaryDomains.Bounds.TriangleGrid

open Matrix FiniteTest Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {V : Type} {d b p q D B : ℕ}


variable [Fintype V] {E : V → V → Prop} [DecidableRel E]

theorem table_digits (hq : 0 < q) (hd : 0 < d) {P : Table V d}
    (hf : Fits .rational E ((p:ℝ)/q) P) (hc : Clears b P) :
    ∃ c : Digits V d b, accept E p q c = true ∧ P = rationalTable b (matrices c) := by
  obtain ⟨U,rfl⟩ := array_of_common ((common_real hf).mpr hc)
  have hs (v : V) : IntegralSigns true b (U v) :=
    (integral_signs true _ hc.1).mpr ⟨hf.proj v,hf.coeff v⟩
  obtain ⟨c,rfl⟩ := recover hs (numerators_boxed _ hc.1 hf.proj)
  exact ⟨c,(accept_iff c hq hd hc.1).mpr hf,rfl⟩

end BoundaryDomains.Bounds.TriangleGrid
