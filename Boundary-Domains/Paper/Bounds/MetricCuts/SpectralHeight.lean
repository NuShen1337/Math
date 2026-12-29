import Theoretical.Bounds.MetricCuts.MetricLayer
import Theoretical.Bounds.MetricCuts.LogSpectrum
import Theoretical.Bounds.MetricCuts.CutScore
import Paper.Bounds.Spectra.FrameInput
import Paper.Foundations.Resources.Stability

/-! # The cap at each height for the initial packing -/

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

theorem frame_edges (hp : Fits .complex E 0 P) (hw : Ortho W)
    (he : ∀ i, W i * (W i)ᴴ = P i) (i j : V) (hij : E i j) :
    (W i)ᴴ * W j = 0 := by
  apply norm_le_zero_iff.mp
  rw [cross_control (hw i) (hw j),he,he]
  exact hp.edge i j hij

variable [Fintype V]

theorem spectral_height (hp : Fits .complex E 0 P) (hw : Ortho W)
    (he : ∀ i, W i * (W i)ᴴ = P i) (h : H.PosDef) (hz : 0 < z) (w : ℝ) :
    (∑ i, (height (positive_metric_block h (hw i)) (w + Real.log (1+1/z)):ℝ)) ≤
      capped .complex E d z * height h w := by
  obtain ⟨hh,ht⟩ := window_ratio hz
  obtain ⟨A,ha,hr⟩ := layer_packing h hw (frame_edges hp hw he) w hh
  rw [ht] at ha
  exact count_cut ha hr (fun hn => optimum_le_capped _ _ hz.le hn (height_le h w))

end BoundaryDomains.Bounds.Flow
