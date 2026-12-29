import Theoretical.Foundations.FiniteTest.TablePack
import Theoretical.Foundations.FiniteTest.TableExtract

/-! # Equivalence with a rational-coefficient real feasibility test -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem formula_iff (real : Bool) (T : Graph) (hd : 0 < d) {z : ℚ} (hz : 0 ≤ z) (t : ℚ) :
    ZeroExists (formula real T d z t) ↔
      (t:ℝ) ≤ optimum (field real) T.G.Adj d z := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨hp,hs⟩ := extract hd hz hx
    exact hs.trans hp.le_optimum
  · intro h
    obtain ⟨P,hp,he⟩ := optimum_attained (field real) T.G.Adj d
      (show 0 ≤ (z:ℝ) by exact_mod_cast hz)
    exact compile_witness hd hz hp (h.trans_eq he.symm)

theorem threshold_iff (p : Query) :
    query p ↔ (0 < p.2.1 ∧ 0 ≤ p.2.2.1) ∧
      ZeroExists (formula false p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  constructor
  · rintro ⟨hd,hz,h⟩
    exact ⟨⟨hd,hz⟩,(formula_iff false _ hd hz _).mpr h⟩
  · rintro ⟨⟨hd,hz⟩,h⟩
    exact ⟨hd,hz,(formula_iff false _ hd hz _).mp h⟩

end BoundaryDomains.FiniteTest
