import Theoretical.Bounds.HeightBase.InfiniteDegree
import Theoretical.Bounds.HeightBase.DenominatorNorm

/-! # Homogeneous height of integral coordinates under base change -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Real NumberField Height Module Finset
open scoped NumberField Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
variable [Algebra K L] [FiniteDimensional K L]

theorem tuple_extension {ι : Type} [Finite ι] {x : ι → 𝓞 K} (hx : x ≠ 0) :
    mulHeight (fun i => algebraMap K L (x i : K)) =
      mulHeight (fun i => (x i : K)) ^ finrank K L := by
  have hy : (fun i => algebraMap K L (x i : K)) ≠ 0 := by
    intro h
    exact tuple_nonzero hx (funext fun i => (algebraMap K L).injective
      ((congrFun h i).trans (map_zero _).symm))
  rw [NumberField.mulHeight_eq hy,NumberField.mulHeight_eq (tuple_nonzero hx),
    arch_tower (L:=L) (fun i => (x i : K)),finite_tower hx,mul_pow]

theorem tuple_division (x y : 𝓞 K) (hy : y ≠ 0) :
    mulHeight₁ (algebraMap K L ((x : K)/(y : K))) =
      mulHeight₁ ((x : K)/(y : K)) ^ finrank K L := by
  have hx : (![x,y] : Fin 2 → 𝓞 K) ≠ 0 := fun h => hy (congrFun h 1)
  have h := tuple_extension (L:=L) hx
  have h₁ : (fun i => algebraMap K L ((![x,y] i : 𝓞 K) : K)) =
      ![algebraMap K L (x : K),algebraMap K L (y : K)] := by
    funext i; fin_cases i <;> rfl
  have h₂ : (fun i => ((![x,y] i : 𝓞 K) : K)) = ![(x:K),(y:K)] := by
    funext i; fin_cases i <;> rfl
  rw [h₁,h₂,← mulHeight₁_div_eq_mulHeight,← mulHeight₁_div_eq_mulHeight] at h
  rw [map_div₀]
  exact h

end BoundaryDomains.Bounds.LogPotential
