import Theoretical.Bounds.HeightExamples.RawHeight

/-! # Factorization of the monic minimal polynomial of a primitive generator -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Real NumberField Height Module Finset
open scoped NumberField Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
open Polynomial
variable {p : ℤ[X]} {ι : Type}

theorem generator_factor (b : PowerBasis ℚ K) :
    (minpoly ℚ b.gen).map (algebraMap ℚ ℂ) = ∏ φ : K →+* ℂ, (X-C (φ b.gen)) := by
  have hm := (minpoly.monic (Algebra.IsIntegral.isIntegral b.gen)).map (algebraMap ℚ ℂ)
  have hs : ((minpoly ℚ b.gen).map (algebraMap ℚ ℂ)).Separable :=
    Polynomial.Separable.map (Algebra.IsSeparable.isSeparable ℚ b.gen)
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic hm]
  let e := (RingHom.equivRatAlgHom K ℂ).trans (b.liftEquiv' (B:=ℂ))
  rw [Fintype.prod_equiv e (fun φ => X-C (φ b.gen)) (fun u => X-C u.val)
    (fun φ => rfl), Finset.prod_mem_multiset _ _ (fun x => X-C x) (fun _ => rfl),
    Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (nodup_roots hs)]

theorem generator_logs (b : PowerBasis ℚ K) :
    (∑ φ : K →+* ℂ, posLog ‖φ b.gen‖) =
      (((minpoly ℚ b.gen).aroots ℂ).map (fun z => posLog ‖z‖)).sum := by
  have hs : ((minpoly ℚ b.gen).map (algebraMap ℚ ℂ)).Separable :=
    Polynomial.Separable.map (Algebra.IsSeparable.isSeparable ℚ b.gen)
  let e := (RingHom.equivRatAlgHom K ℂ).trans (b.liftEquiv' (B:=ℂ))
  rw [Fintype.sum_equiv e (fun φ => posLog ‖φ b.gen‖) (fun u => posLog ‖u.val‖)
    (fun _ => rfl), Finset.sum_mem_multiset _ _ (fun x => posLog ‖x‖) (fun _ => rfl),
    Finset.sum_eq_multiset_sum, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr (nodup_roots hs)]

end BoundaryDomains.Bounds.LogPotential
