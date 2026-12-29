import Theoretical.Bounds.CertifiedFrames.SampleElimination
import Paper.Bounds.CertifiedFrames.PivotResult

/-! # The normalized column and the recursive factor recover the input Gram -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

open Matrix Factor Spectral
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

variable {d r j N : ℕ} {i : Fin d} {A : Grid d d} {B : Grid d r}
  {P : Square d} {C : Fin d → Fin d → Isolator.Data} {X : Block ℂ d r}

theorem prepend_records (ha : Records A P) (hj : 0 < lower (A i i) j)
    (hb : Records B X) :
    Records (prepend (factorColumn A i j) B) (firstColumn (normalized P i) X) := by
  intro u l
  cases l using Fin.cases with
  | zero => simpa [prepend,firstColumn] using sample_column ha hj u
  | succ k => simpa [prepend,firstColumn] using hb u k

theorem prepend_algebraic (hf : ∀ u v, RealAlg (P u v)) (hi : 0 < P i i)
    (hx : ∀ u v, RealAlg (X u v)) :
    ∀ u v, RealAlg (firstColumn (normalized P i) X u v) := by
  intro u l
  cases l using Fin.cases with
  | zero => simpa [firstColumn] using normalized_real hf hi u
  | succ k => simpa [firstColumn] using hx u k

theorem prepend_recovers (hi : 0 < P i i) (hx : X*Xᴴ = residual P i) :
    let Y := firstColumn (normalized P i) X
    Y*Yᴴ = P := by
  let x : ℂ := Real.sqrt (((P i i).re)⁻¹)
  have hs : star x = x := (root_square hi).1
  have ht : x*x = (P i i)⁻¹ := (root_square hi).2
  ext u v
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  simp only [firstColumn,of_apply,conjTranspose_apply,Fin.cons_zero,Fin.cons_succ]
  have h : ∑ k, X u k * star (X v k) = P u v - (P i i)⁻¹ * (P u i * star (P v i)) :=
    congrArg (fun M : Square d => M u v) hx
  rw [h]
  change x * P u i * star (x * P v i) + _ = _
  rw [star_mul,hs,← ht]
  ring

end BoundaryDomains.Bounds.FrameCode
