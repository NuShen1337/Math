import Paper.Inverse.Readout.TrackColumns
import Paper.Inverse.Window.CapFormula
import Paper.Inverse.GraphScore.SquarePrice
import Theoretical.Inverse.Continuity.LightReading

/-! # The rank and mean-square inequalities on the first graph -/

noncomputable section
namespace BoundaryDomains.Compiler

open Matrix Reader
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Classical

variable {d m n k : ℕ} {V W J I : Type} {F : Coeff} {z t : ℝ}
variable {Z : Axes d m} {A : Block ℂ d m} {i j : Axis}

open Gauge

variable {L : J → Row V} {a : Allowance} {P : Table (Node L) d} {j : J}

open Program

variable [Fintype J] (L : J → Row V) (f : J → Expr V)

theorem light_reverse (h : ∀ j, ∀ X : Table V m, (L j).value X = eval X (f j))
    (hm : 0 < m) :
    price .complex f m 0 / 2^200 ≤
      (amount L:ℝ) - optimum F (lightGraph L) (11*m) 0 := by
  obtain ⟨P,hp,he⟩ := weighted_optimum F (finish L) (occurrence L) (11*m) le_rfl
  obtain ⟨U,hu⟩ := track_rank hp
  rw [lightGraph,← he,light_account hp (by norm_num) (by positivity)]
  rw [realized_count L f h] at hu
  exact (div_le_div_of_nonneg_right (price_le f 0 (tuple_feasible U)) (by norm_num)).trans
    (light_rank_scale hm hu)

theorem light_mean (h : ∀ j, ∀ X : Table V m, (L j).value X = eval X (f j))
    (hm : 0 < m) (hz : 0 ≤ z) (ht : z ≤ 1/40) :
    ∃ Y : Table V m, Feasible .complex Y ∧
      (∑ j, hsSquare (eval Y (f j))) ≤
        (2:ℝ)^200 * ((Fintype.card J:ℝ)*z^2 +
          ((amount L:ℝ) - optimum F (lightGraph L) (11*m) z)) := by
  obtain ⟨P,hp,he⟩ := weighted_optimum F (finish L) (occurrence L) (11*m) hz
  obtain ⟨U,hu⟩ := track_mean hp hz ht
  refine ⟨tuple U,tuple_feasible U,?_⟩
  rw [lightGraph,← he,light_account hp (by linarith) (by positivity)]
  simp only [h] at hu
  unfold hsSquare
  rw [← Finset.sum_div]
  exact light_mean_scale hm hu

theorem light_minimum [Fintype V]
    (h : ∀ j, ∀ X : Table V m, (L j).value X = eval X (f j))
    (hm : 0 < m) :
    ∃ Y : Table V m, Feasible .complex Y ∧
      (∀ X : Table V m, Feasible .complex X →
        ∑ j, hsSquare (eval Y (f j)) ≤ ∑ j, hsSquare (eval X (f j))) ∧
      ∀ z : ℝ, 0 ≤ z → z ≤ 1/40 → (∑ j, hsSquare (eval Y (f j))) ≤
        (2:ℝ)^200 * ((Fintype.card J:ℝ)*z^2 +
          ((amount L:ℝ) - optimum .complex (lightGraph L) (11*m) z)) := by
  obtain ⟨Y,hy,hmin⟩ := square_minimum f m
  refine ⟨Y,hy,hmin,fun z hz ht => ?_⟩
  obtain ⟨X,hx,he⟩ := light_mean (F := .complex) L f h hm hz ht
  exact (hmin X hx).trans he

end BoundaryDomains.Compiler
