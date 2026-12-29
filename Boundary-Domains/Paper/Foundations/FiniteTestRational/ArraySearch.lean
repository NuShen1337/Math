import Theoretical.Foundations.FiniteTestRational.IntegerBudget

/-! # Exhaustive search with a denominator cap and unbounded witness search -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

theorem capped_search (real : Bool) (T : Graph) {B D p q : ℕ} {t : ℚ} (hq : 0 < q) :
    cappedWitness real T.G.Adj D B p q t ↔
      ∃ d ≤ D, 0 < d ∧ ∃ b ≤ B, available real ((T,d,p,q,t),b) := by
  constructor
  · rintro ⟨d,hd,hu,b,hb,h⟩
    exact ⟨d,hu,hd,b,hb,(available_iff real T hd hq).mpr h⟩
  · rintro ⟨d,hu,hd,b,hb,h⟩
    exact ⟨d,hd,hu,b,hb,(available_iff real T hd hq).mp h⟩

theorem unbounded_search (real : Bool) (T : Graph) {p q : ℕ} {t : ℚ} (hq : 0 < q) :
    Reaches (subfield real) T.G.Adj ((p:ℝ)/q) t d ↔
      0 < d ∧ ∃ b, available real ((T,d,p,q,t),b) := by
  constructor
  · rintro ⟨hd,P,hf,hs⟩
    obtain ⟨b,hb⟩ := common_exists hf
    exact ⟨hd,b,(available_iff real T hd hq).mpr ⟨P,hb,hf,hs⟩⟩
  · rintro ⟨hd,b,h⟩
    obtain ⟨P,_,hp⟩ := (available_iff real T hd hq).mp h
    exact ⟨hd,P,hp⟩

end BoundaryDomains.FiniteTest
