import Theoretical.Foundations.Quartic.DegreeFix
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # The imaginary unit doubles the degree of a real simple field -/

noncomputable section
namespace BoundaryDomains.RankCost

open Complex Polynomial IntermediateField
open scoped Classical ComplexConjugate IntermediateField

theorem fixed_simple {r : ℝ} {z : ℂ} (h : z ∈ ℚ⟮(r:ℂ)⟯) : conj z = z := by
  refine IntermediateField.adjoin_induction ℚ (p := fun x _ => conj x = x)
    ?_ ?_ ?_ ?_ ?_ h
  · intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact conj_ofReal _
  · intro q
    exact map_ratCast (starRingEnd ℂ) q
  · intro x y _ _ hx hy
    rw [map_add,hx,hy]
  · intro x _ hx
    rw [map_inv₀,hx]
  intro x y _ _ hx hy
  rw [map_mul,hx,hy]

theorem imaginary_degree (K : Type) [Field K] [Algebra K ℂ]
    (h : ∀ x : K, conj (algebraMap K ℂ x) = algebraMap K ℂ x) :
    Module.finrank K K⟮I⟯ = 2 := by
  let f : K[X] := X^2 + C 1
  have hm : f.Monic := monic_X_pow_add_C _ (by decide)
  have hz : aeval I f = 0 := by simp [f,I_sq]
  have hi : IsIntegral K I := ⟨_,hm,hz⟩
  rw [IntermediateField.adjoin.finrank hi]
  refine (natDegree_le_natDegree (minpoly.min K I hm hz) |>.trans
    natDegree_X_pow_add_C.le).antisymm ?_
  apply (minpoly.two_le_natDegree_iff hi).mpr
  rintro ⟨x,hx⟩
  have hc := h x
  rw [hx,conj_I] at hc
  have := congrArg Complex.im hc
  norm_num at this

theorem imaginary_over_rationals : Module.finrank ℚ ℚ⟮I⟯ = 2 :=
  imaginary_degree ℚ (fun q => map_ratCast (starRingEnd ℂ) q)

theorem imaginary_over_real_root (r : ℝ) :
    Module.finrank ℚ⟮(r:ℂ)⟯ (ℚ⟮(r:ℂ)⟯)⟮I⟯ = 2 :=
  imaginary_degree _ (fun x => fixed_simple x.property)

end BoundaryDomains.RankCost
