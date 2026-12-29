import Theoretical.Inverse.Programs.SquareMinimum
import Theoretical.Inverse.Programs.TraceThreshold
import Paper.Inverse.GraphScore.GateForward
import Paper.Inverse.Paths.GateSheet
import Theoretical.Inverse.Shortening.ShortPrice

/-! # Proposition 15.2. The two direct comparisons on one graph -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Short Program

variable [Fintype J] (L : J → Row V) {Y : Table V m}

variable [Fintype V] (f : J → Expr V)

theorem light_square (h : ∀ j, ∀ X : Table V m, (L j).value X = eval X (f j))
    (hm : 0 < m) (hz : 0 < z) :
    ∃ Y : Table V m, Feasible .complex Y ∧
      (∀ X : Table V m, Feasible .complex X →
        ∑ j, hsSquare (eval Y (f j)) ≤ ∑ j, hsSquare (eval X (f j))) ∧
      (amount L : ℝ) - optimum .complex (lightGraph L) (11*m) z ≤
        (∑ j, hsSquare (eval Y (f j))) / (11*z^2) := by
  obtain ⟨X,hx,hs⟩ := square_minimum f m
  refine ⟨X,hx,hs,(light_bound L hx hm hz.le).trans ?_⟩
  rw [realized_count L f h,le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (show (numerator f z X : ℝ) / m / 11 * (11*z^2) =
    z^2 * ((numerator f z X : ℝ) / m) by ring)) (eval_hs_lower f z hm X)

theorem direct_construction :
    ∃ p : Fin (rows f).length → Row (Wires f),
      (∀ j, ∀ {d : ℕ} (X : Table (Wires f) d), (p j).value X = eval X (shorten f j)) ∧
      Fintype.card (Light p) = 11 * amount p ∧ amount p ≤ 3161 * (rows f).length ∧
      ∀ m : ℕ, 0 < m →
        ((amount p : ℝ) - optimum .complex (lightGraph p) (11*m) 0 ≤
          price .complex (shorten f) m 0 / 11) ∧
        (∀ z : ℝ, 0 < z → ∃ Y : Table (Wires f) m, Feasible .complex Y ∧
          (∀ X : Table (Wires f) m, Feasible .complex X →
            ∑ j, hsSquare (eval Y (shorten f j)) ≤ ∑ j, hsSquare (eval X (shorten f j))) ∧
          (amount p : ℝ) - optimum .complex (lightGraph p) (11*m) z ≤
            (∑ j, hsSquare (eval Y (shorten f j))) / (11*z^2)) ∧
        (∀ B : ℕ, ∀ z : ℝ, 0 ≤ z → (quota p B : ℝ) - optimum .complex (sharpGraph p B) (11*m) z ≤
          price .complex (shorten f) m z) := by
  obtain ⟨p,hp⟩ := short_rows f
  refine ⟨p,hp,light_size p,by simpa using amount_bound p,fun m hm =>
    ⟨light_price p _ (fun j => hp j) hm le_rfl,
      fun z hz => light_square p _ (fun j => hp j) hm hz,
      fun B z hz => sharp_price p _ B (fun j => hp j) hm hz⟩⟩

end BoundaryDomains.Compiler
