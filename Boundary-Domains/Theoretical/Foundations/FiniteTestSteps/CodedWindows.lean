import Statement.Foundations.FiniteTestSteps.DecodedTable
import Theoretical.Foundations.Oracle.RatRules
import Theoretical.Foundations.Oracle.OracleSearch

/-! # A positive denominator for any nonnegative rational window -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem window_pair (z : ℚ) : ∃ p q : ℕ, 0 < q ∧ (0 ≤ z → z = (p:ℚ)/q) := by
  refine ⟨z.num.toNat,z.den,z.den_pos,fun h => ?_⟩
  have hn : 0 ≤ z.num := Rat.num_nonneg.mpr h
  have he : (z.num.toNat:ℚ) = z.num := by exact_mod_cast Int.toNat_of_nonneg hn
  rw [he,Rat.num_div_den]

theorem window_run :
    ∃ f : ℚ → ℕ × ℕ, Run Zero f ∧ ∀ z, 0 < (f z).2 ∧ (0 ≤ z → z = ((f z).1:ℚ)/(f z).2) := by
  have hz : Run Zero (@Prod.fst ℚ (ℕ × ℕ)) := Run.fst
  have hp : Run Zero (fun a : ℚ × ℕ × ℕ => a.2.1) := Run.snd.left
  have hq : Run Zero (fun a : ℚ × ℕ × ℕ => a.2.2) := Run.snd.right
  have he := ((Run.const 0).nlt hq).and (((Run.const 0).qle hz).imp
    (hz.qeq (hp.toRat.qdiv hq.toRat)))
  apply he.select
  intro z
  obtain ⟨p,q,h⟩ := window_pair z
  exact ⟨(p,q),h⟩

theorem encode_window :
    ∃ f : Query → TestData, Run Zero f ∧ ∀ x, 0 < (f x).2.2.2.1 ∧
      (0 ≤ x.2.2.1 → fromNumbers (f x) = x) := by
  obtain ⟨g,hg,he⟩ := window_run
  have hx : Run Zero (@id Query) := Run.id
  have hh := hg.comp hx.right.right.left
  refine ⟨_,hx.left.pair (hx.right.left.pair
    (hh.left.pair (hh.right.pair hx.right.right.right))),?_⟩
  rintro ⟨T,d,z,t⟩
  refine ⟨(he z).1,fun hz => ?_⟩
  change (T,d,((g z).1:ℚ)/(g z).2,t) = _
  rw [← (he z).2 hz]

end BoundaryDomains.FiniteTest
