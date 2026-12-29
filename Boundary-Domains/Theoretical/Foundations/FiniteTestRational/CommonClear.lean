import Statement.Foundations.FiniteTestRational.RationalOrder
import Theoretical.Foundations.FiniteTestRational.ScaleHermitian

/-! # Equivalence of denominator certificates and numerator arrays -/

noncomputable section
namespace BoundaryDomains.FiniteTest

open Matrix Effective Finset
variable {A B : Type} [Alphabet A] [Alphabet B]
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {V W J I : Type} {F : Coeff} {d m n k : ℕ} {z t : ℝ}

variable {b : ℕ}

theorem common_of_array (U : V → IntBlock d) (hb : 0 < b) :
    Common b (rationalTable b U) := by
  refine ⟨hb,fun v i j => ⟨U v i j,?_⟩⟩
  exact congrArg (fun M : Square d => M i j) (scalar_unpack (U v) hb).symm

theorem array_of_common {P : Table V d} (h : Common b P) :
    ∃ U : V → IntBlock d, P = rationalTable b U := by
  choose f hf using h.2
  have hb := h.1
  refine ⟨fun v => Matrix.of (f v),?_⟩
  funext v
  ext i j
  change P v i j = (b:ℂ)⁻¹ * (f v i j:ℂ)
  rw [← hf,inv_mul_cancel_left₀ (by positivity : (b:ℂ) ≠ 0)]

theorem common_real {P : Table V d} {E : V → V → Prop} (h : Fits .rational E z P) :
    Common b P ↔ Clears b P := by
  constructor
  · rintro ⟨hb,hc⟩
    refine ⟨hb,fun v i j => ?_⟩
    obtain ⟨u,hu⟩ := hc v i j
    obtain ⟨r,hr⟩ := h.coeff v i j
    have hi : (u.im : ℝ) = 0 := by
      rw [GaussianInt.intCast_im,← hu,hr]
      simp
    have hi' : u.im = 0 := by exact_mod_cast hi
    exact ⟨u.re,by rw [hu,GaussianInt.toComplex_def,hi'];simp⟩
  · rintro ⟨hb,hc⟩
    refine ⟨hb,fun v i j => ?_⟩
    obtain ⟨r,hr⟩ := hc v i j
    exact ⟨⟨r,0⟩,by simp [GaussianInt.toComplex_def',hr]⟩

end BoundaryDomains.FiniteTest
