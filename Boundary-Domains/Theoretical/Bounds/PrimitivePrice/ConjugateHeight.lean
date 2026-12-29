import Theoretical.Bounds.PrimitivePrice.LogDenominator
import Mathlib.FieldTheory.Normal.Closure

/-! # The normal closure realizes all conjugate embeddings in one number field -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Real NumberField Height Module Finset
open scoped NumberField Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
open Polynomial
variable {p : ℤ[X]} {ι : Type}

open IntermediateField

theorem conjugate_height {c : ℕ} (x : K) (hc : 0 < c) (hp : p.IsPrimitive)
    (he : p.map (Int.castRingHom ℂ) = C (c:ℂ) * ∏ φ : K →+* ℂ, (X-C (φ x))) :
    (finrank ℚ K:ℝ) * absLogHeight₁ x =
      log (c:ℝ) + ∑ φ : K →+* ℂ, posLog ‖φ x‖ := by
  let L := normalClosure ℚ K ℂ
  let : NumberField L := {}
  let f : (K →+* ℂ) → K →+* L := fun φ =>
    (φ.toRatAlgHom.codRestrict L.toSubalgebra
      (fun a => φ.toRatAlgHom.fieldRange_le_normalClosure ⟨a,rfl⟩)).toRingHom
  have hf (φ : K →+* ℂ) (a : K) : L.val (f φ a) = φ a := rfl
  have hb (ψ : L →+* ℂ) : Function.Bijective (fun i => ψ.comp (f i)) := by
    apply Function.Injective.bijective_of_finite
    intro φ σ h
    apply RingHom.ext
    intro a
    rw [← hf φ,← hf σ,ψ.injective (show ψ (f φ a) = ψ (f σ a) from DFunLike.congr_fun h a)]
  have hg : p.map (Int.castRingHom L) = C (c:L) * ∏ i, (X-C (f i x)) := by
    apply Polynomial.map_injective L.val.toRingHom L.val.injective
    rw [Polynomial.map_map,show L.val.toRingHom.comp (Int.castRingHom L) =
      Int.castRingHom ℂ from Subsingleton.elim _ _,he,Polynomial.map_mul,Polynomial.map_prod]
    simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Polynomial.map_natCast,map_natCast]
    rfl
  simpa only [NumberField.Embeddings.card] using embedding_height_formula f hb x hc hp hg

end BoundaryDomains.Bounds.LogPotential
