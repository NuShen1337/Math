import Paper.Inverse.GraphScore.LightPrice
import Paper.Inverse.GraphScore.SharpPrice
import Theoretical.Inverse.Programs.ProgramPrice

/-! # The two graph losses for a given polynomial list -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

variable [Fintype J] (L : J → Row V) {Y : Table V m}

variable (f : J → Expr V)

theorem realized_count (h : ∀ j, ∀ X : Table V m, (L j).value X = eval X (f j))
    (X : Table V m) (z : ℝ) : shortCount L X z = numerator f z X := by
  simp only [shortCount,h,numerator]

theorem light_price (h : ∀ j, ∀ X : Table V m, (L j).value X = eval X (f j))
    (hm : 0 < m) (hz : 0 ≤ z) :
    (amount L : ℝ) - optimum .complex (lightGraph L) (11*m) z ≤
      price .complex f m z / 11 := by
  obtain ⟨X,hx,he⟩ := price_attained .complex f m z
  rw [← he,← realized_count L f h]
  exact light_bound L hx hm hz

theorem sharp_price (B : ℕ) (h : ∀ j, ∀ X : Table V m, (L j).value X = eval X (f j))
    (hm : 0 < m) (hz : 0 ≤ z) :
    (quota L B : ℝ) - optimum .complex (sharpGraph L B) (11*m) z ≤
      price .complex f m z := by
  obtain ⟨X,hx,he⟩ := price_attained .complex f m z
  rw [← he,← realized_count L f h]
  exact sharp_bound L B hx hm hz

end BoundaryDomains.Compiler
