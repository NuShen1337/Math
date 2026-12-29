import Theoretical.Bounds.PrimitivePrice.ConjugateHeight
import Theoretical.Bounds.PrimitivePrice.PolynomialFactor
import Theoretical.Bounds.PrimitivePrice.PrimitivePart

/-! # The normalized place sum agrees with the primitive polynomial convention -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Real NumberField Height Module Finset
open scoped NumberField Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
open Polynomial
variable {p : ℤ[X]} {ι : Type}

open IntermediateField
open scoped IntermediateField

theorem generator_height (b : PowerBasis ℚ K) {c : ℕ} (hc : 0 < c)
    (hp : p.IsPrimitive)
    (he : p.map (Int.castRingHom ℚ) = C (c:ℚ) * minpoly ℚ b.gen) :
    absLogHeight₁ b.gen =
      (log (c:ℝ) + (((minpoly ℚ b.gen).aroots ℂ).map (fun z => posLog ‖z‖)).sum) /
        (finrank ℚ K:ℝ) := by
  have hr := congrArg (Polynomial.map (algebraMap ℚ ℂ)) he
  rw [Polynomial.map_map,show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) =
    Int.castRingHom ℂ from Subsingleton.elim _ _,Polynomial.map_mul,Polynomial.map_C,
    map_natCast, generator_factor] at hr
  rw [eq_div_iff (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'),mul_comm,← generator_logs]
  exact conjugate_height _ hc hp hr

theorem polynomial_height (x : K) {c : ℕ} (hc : 0 < c) (hp : p.IsPrimitive)
    (he : p.map (Int.castRingHom ℚ) = C (c:ℚ) * minpoly ℚ x) :
    absLogHeight₁ x =
      (log (c:ℝ) + (((minpoly ℚ x).aroots ℂ).map (fun z => posLog ‖z‖)).sum) /
        ((minpoly ℚ x).natDegree:ℝ) := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  let : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
  let : NumberField ℚ⟮x⟯ := {}
  let b : PowerBasis ℚ ℚ⟮x⟯ := adjoin.powerBasis hx
  have hm : minpoly ℚ b.gen = minpoly ℚ x := by
    rw [show b = adjoin.powerBasis hx by rfl, adjoin.powerBasis_gen,minpoly_gen]
  have hf : absLogHeight₁ b.gen = absLogHeight₁ x :=
    (absolute_embedding (algebraMap ℚ⟮x⟯ K) b.gen).symm
  have ha := generator_height b hc hp (by rw [hm,he])
  rw [hm,adjoin.finrank hx,hf] at ha
  exact ha

theorem integral_formula (x : K) :
    ∃ (p : ℤ[X]) (c : ℕ), 0 < c ∧ p.IsPrimitive ∧
      p.map (Int.castRingHom ℚ) = C (c:ℚ) * minpoly ℚ x ∧
      logHeight₁ x / (finrank ℚ K:ℝ) =
        (log (c:ℝ) + (((minpoly ℚ x).aroots ℂ).map (fun z => posLog ‖z‖)).sum) /
          ((minpoly ℚ x).natDegree:ℝ) := by
  obtain ⟨p,c,hc,hp,he⟩ := positive_primitive (minpoly.monic (Algebra.IsIntegral.isIntegral x))
  exact ⟨p,c,hc,hp,he,(absolute_degree x).symm.trans (polynomial_height x hc hp he)⟩

end BoundaryDomains.Bounds.LogPotential
