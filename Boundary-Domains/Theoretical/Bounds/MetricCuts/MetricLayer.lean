import Theoretical.Bounds.MetricCuts.ColumnCut
import Theoretical.Bounds.MetricCuts.LostNorm
import Theoretical.Bounds.MetricCuts.CompressionTest

/-! # A packing at each retained spectral level -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

open Spectral Unitary
variable {J H M R : Square d} {q s w p a b : ℝ}
variable {U : Block ℂ d n} {B : Block ℂ d k}

variable {W : Frames ℂ d r}

theorem layer_packing (h : H.PosDef) (hw : Ortho W) (he : ∀ i j, E i j → (W i)ᴴ*W j = 0)
    (w : ℝ) (hs : Real.exp (-s) < 1) :
    ∃ P : Table V (height h w), Fits .complex E (Real.exp (-s)/(1-Real.exp (-s))) P ∧
      ∀ i, (P i).rank = height (positive_metric_block h (hw i)) (w+s) := by
  obtain ⟨U,_,hu⟩ := spectral_frame h w
  choose Z hi hb using fun i => keep_columns h (hw i) (w+s)
  let l := fun i => height (positive_metric_block h (hw i)) (w+s)
  let A : Frames ℂ d l := fun i => W i * Z i
  have ha : Ortho A := hi
  have ht (i j) (hij : E i j) : (A i)ᴴ*A j = 0 := by
    unfold A
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (W i)ᴴ,he i j hij,
      Matrix.mul_zero,Matrix.zero_mul]
  have hl (i) : ‖(1-spectral h (Real.exp w))*A i‖^2 ≤ Real.exp (-s) :=
    discarded h w s (hb i)
  exact compressed_table hu (spectral_proj h _) ha ht hl hs

end BoundaryDomains.Bounds.Flow
