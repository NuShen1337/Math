import Statement.Bounds.CertifiedFrames.FrameMeaning
import Theoretical.Bounds.CertifiedFrames.SignedRoot
import Theoretical.Bounds.CertifiedFrames.BracketPrecision
import Theoretical.Bounds.CertifiedFrames.SampleInverse
import Theoretical.Foundations.Coefficients.Pivot

/-! # Entry codes and the positive pivot test -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

open Matrix Factor Spectral
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

variable {d r j N : ℕ} {i : Fin d} {A : Grid d d} {B : Grid d r}
  {P : Square d} {C : Fin d → Fin d → Isolator.Data} {X : Block ℂ d r}

theorem real_entry {z : ℂ} (h : z.im = 0) : (z.re : ℂ) = z :=
  Complex.ext rfl h.symm

theorem has_code (hp : ∀ i j, RealAlg (P i j)) : ∃ C, Input C P := by
  have h (u v : Fin d) : IsAlgebraic ℚ (P u v).re := by
    let f : ℝ →ₐ[ℚ] ℂ := Complex.ofRealAm.restrictScalars ℚ
    rw [← isAlgebraic_algHom_iff f f.injective]
    change IsAlgebraic ℚ (((P u v).re : ℝ) : ℂ)
    rw [real_entry (hp u v).real]
    exact (hp u v).integral.isAlgebraic
  choose c hc using fun u v => oriented_code (h u v)
  exact ⟨c,fun u v => ⟨(hp u v).real,hc u v⟩⟩

theorem oracle_records (hc : Input C P) : Records (oracle C) P :=
  fun u v => ⟨(hc u v).1,digit_approximation (hc u v).2⟩

theorem pivot_available (ha : Records A P) (hp : P.PosSemidef) (hr : P.rank = r+1) :
    ∃ i j, 0 < lower (A i i) j := by
  have hn : P ≠ 0 := by intro h; simp [h] at hr
  obtain ⟨i,hi⟩ := pivot_index hp hn
  exact ⟨i,lower_pos (ha i i).2 (Complex.pos_iff.mp hi).1⟩

theorem pivot_positive (ha : Records A P) (hj : 0 < lower (A i i) j) : 0 < P i i :=
  Complex.pos_iff.mpr ⟨lt_of_lt_of_le (Rat.cast_pos.mpr hj)
    (lower_le (ha i i).2 j),(ha i i).1.symm⟩

end BoundaryDomains.Bounds.FrameCode
