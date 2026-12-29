import Theoretical.Inverse.TraceScale.FloorTrace
import Paper.Inverse.FiniteTrace.SourceFactor

/-! # The coordinate flags give an isometric trace scale in the product -/

noncomputable section
namespace BoundaryDomains.Tracial

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V J I : Type} {w : Ultrafilter ℕ} {d k m n : ℕ}
  {A B C : SeqMat} {x y z : ℝ}

theorem flag_trace (hw : (w:Filter ℕ) ≤ atTop) (hx : 0 ≤ x) (hu : x ≤ 1) :
    tau w (quotient w (flag x)) = (x:ℂ) := by
  apply tendsto_nhds_unique (tau_limit w (flag x))
  apply ((Complex.continuous_ofReal.tendsto _).comp ((approaching_rank x hx).mono_left hw)).congr
  intro n
  change (((⌊x*n⌋₊:ℝ)/n : ℝ):ℂ) = mean ((flag x).val n)
  rw [mean_projection (flag_range x n),flag_rank hx hu]

theorem flag_gap (hw : (w:Filter ℕ) ≤ atTop) (hy : 0 ≤ y) (h : y ≤ x) (hu : x ≤ 1) :
    squareTwo (tau w) (quotient w (flag x)-quotient w (flag y)) = x-y := by
  have ha := projection_image (P:=flag x) w (flag_range x)
  have hb := projection_image (P:=flag y) w (flag_range y)
  have he : quotient w (flag x)*quotient w (flag y) = quotient w (flag y) := by
    rw [← map_mul,flag_mul h]
  have hf := congrArg star he
  rw [star_mul,ha.1,hb.1] at hf
  rw [squareTwo,star_sub,ha.1,hb.1,sub_mul,mul_sub,mul_sub,ha.2,hb.2,he,hf,sub_self,sub_zero,
    tau_sub,flag_trace hw (hy.trans h) hu,flag_trace hw hy (h.trans hu),Complex.sub_re,
    Complex.ofReal_re,Complex.ofReal_re]

end BoundaryDomains.Tracial
