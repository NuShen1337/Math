import Theoretical.Bounds.CertifiedFrames.PositiveSearch
import Theoretical.Bounds.FrameRounding.EntryPerturb
import Mathlib.Data.Rat.Floor

/-! # The rational mesh and nearest-integer operation agree with the analytic model -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

open Matrix Factor Spectral
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

variable {d r j N : ℕ} {i : Fin d} {A : Grid d d} {B : Grid d r}
  {P : Square d} {C : Fin d → Fin d → Isolator.Data} {X : Block ℂ d r}

theorem mesh_real (B : Grid d r) (N : ℕ) : Entries .real (lift B N) :=
  fun _ _ => Complex.ratCast_im _

theorem mesh_error (hb : Records B X) (hn : 0 < N) (u : Fin d) (v : Fin r) :
    ‖X u v - lift B N u v‖ ≤ 1/(4*(N:ℝ)) := by
  have hh := (hb u v).2 (4*N)
  have he : lift B N u v = (((B u v (4*N) : ℚ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_ratCast]
    rfl
  rw [he,← real_entry (hb u v).1,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_sub_comm]
  rw [tolerance_cast,Nat.cast_mul,Nat.cast_ofNat] at hh
  exact hh.trans (one_div_le_one_div_of_le (by positivity) (by linarith))

theorem integer_answer (B : Grid d r) (N : ℕ) :
    integerFrame B N = GridCost.rounded N (lift B N) := by
  ext i j
  change round ((N:ℚ)*mesh B N i j) = round ((N:ℝ)*((mesh B N i j : ℂ)).re)
  rw [← Rat.round_cast (α := ℝ),Rat.cast_mul,Rat.cast_natCast,Complex.ratCast_re]

end BoundaryDomains.Bounds.FrameCode
