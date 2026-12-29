import Statement.Inverse.MixedMoments.ImaginaryData
import Paper.Inverse.MixedMoments.MixedTests

/-! # The imaginary component of a source trace with scalar imaginary unit -/

noncomputable section
namespace BoundaryDomains.Moment

open scoped Classical

open Tracial Program Filter

variable {ι : Type*} {w : Ultrafilter ℕ}

theorem scalar_i (w : Ultrafilter ℕ) :
    algebraMap ℂ (Product w) Complex.I ∈ unitary (Product w) ∧
    algebraMap ℂ (Product w) Complex.I * algebraMap ℂ (Product w) Complex.I = -1 := by
  let J := algebraMap ℂ (Product w) Complex.I
  have hs : star J = -J := by simp [J,scalar_star]
  have h : J*J = -1 := by unfold J; rw [← map_mul,Complex.I_mul_I,map_neg,map_one]
  exact ⟨⟨by change star J * J = 1; rw [hs,neg_mul,h,neg_neg],
    by change J * star J = 1; rw [hs,mul_neg,h,neg_neg]⟩,h⟩

theorem imaginary_eq (Y : Option ι → Product w)
    (hy : Y none = algebraMap ℂ _ Complex.I) (h : Expr ι) :
    polynomial Y (imaginary h) =
      (-Complex.I/2) • (polynomial (Y ∘ some) h - star (polynomial (Y ∘ some) h)) := by
  simp only [imaginary,polynomial,hy,poly_rename,Rat.cast_div,Rat.cast_neg,Rat.cast_one,
    Rat.cast_ofNat,map_neg,map_one,neg_one_mul,← map_mul,← Algebra.smul_def,sub_eq_add_neg]
  congr 1
  ring

theorem imaginary_read (Y : Option ι → Product w)
    (hy : Y none = algebraMap ℂ _ Complex.I) (h : Expr ι) :
    star (polynomial Y (imaginary h)) = polynomial Y (imaginary h) ∧
    tau w (polynomial Y (imaginary h)) = ((tau w (polynomial (Y ∘ some) h)).im:ℂ) := by
  rw [imaginary_eq Y hy]
  constructor
  · rw [Algebra.smul_def,star_mul,scalar_star,star_sub,star_star,
      (Algebra.commutes _ _).symm,← Algebra.smul_def]
    rw [show star (-Complex.I/2) = -(-Complex.I/2) by simp [neg_div],neg_smul,← smul_neg,neg_sub,
      Algebra.smul_def]
  · rw [tau_linear,sub_eq_add_neg,← neg_one_smul ℂ (star _),tau_add,tau_linear,tau_adjoint]
    apply Complex.ext <;> simp
    ring

end BoundaryDomains.Moment
