import Statement.Inverse.FreeFrame.OrbitData

/-! # Extending the part of a unitary that stays in the orbit space -/

noncomputable section
namespace BoundaryDomains.Orbit

open Module Short
open scoped InnerProductSpace Classical

variable {V I : Type} {l : ℕ}
variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D]

variable (K : Submodule ℂ E) [FiniteDimensional ℂ K]

theorem extend_unitary (U : E ≃ₗᵢ[ℂ] E) :
    ∃ A : K ≃ₗᵢ[ℂ] K, ∀ x : K, U (x:E) ∈ K → (A x:E) = U (x:E) := by
  let f : K →ₗ[ℂ] E := U.toLinearEquiv.toLinearMap.comp K.subtype
  let S := K.comap f
  let T : S →ₗᵢ[ℂ] K :=
    { toLinearMap := (f.comp S.subtype).codRestrict K (fun x => x.property)
      norm_map' := fun x => U.norm_map (x.val:E) }
  refine ⟨T.extend.toLinearIsometryEquiv rfl,fun x h => ?_⟩
  let y : S := ⟨x,h⟩
  change (T.extend y.val:E) = (T y:E)
  rw [T.extend_apply y]

theorem extend_all (U : Operators V E) :
    ∃ A : Operators V K, ∀ (a : Letter V) (x : K),
      step U a (x:E) ∈ K → (step A a x:E) = step U a (x:E) := by
  choose A h using fun v => extend_unitary K (U v)
  refine ⟨A,?_⟩
  rintro ⟨v,b⟩ x hx
  cases b with
  | false => exact h v x hx
  | true =>
    let y : K := ⟨(U v).symm (x:E),hx⟩
    have ht : A v y = x := by
      apply Subtype.ext
      have hs : U v (y:E) = (x:E) := (U v).apply_symm_apply _
      exact (h v y (hs.symm ▸ x.property)).trans hs
    exact congrArg Subtype.val (((A v).symm_apply_eq.mpr ht.symm) : (A v).symm x = y)

end BoundaryDomains.Orbit
