import Statement.Bounds.SharpCharge.PairedTarget
import Theoretical.Bounds.SharpCharge.PositiveIndex
import Theoretical.Bounds.LayerPrice.PriceBound

/-! # Removing the h² redundant Hermitian directions -/

noncomputable section
namespace BoundaryDomains.Bounds.Budget

open Matrix Finset Factor Module Inertia Flow
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {r : V → ℕ} {E : V → V → Prop}
variable {d n : ℕ} {p w a b L : ℝ} {U : Block ℂ d n} {W : Frames ℂ d r}
variable {H : Square d}

theorem corner_inverse (hi : Uᴴ*U = 1) (v : Herm n) :
    code n (compress U (unpack d (cornerCode U v))) = v := by
  change code n (compress U (unpack d (code d (sandwich U (unpack n v))))) = _
  rw [unpack_code (sandwich_hermitian _ (unpack_hermitian _))]
  change code n (Uᴴ * (U * unpack n v * Uᴴ) * U) = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hi,Matrix.one_mul,Matrix.mul_assoc,hi,
    Matrix.mul_one,code_unpack]

theorem complementary_zero (hi : Uᴴ*U = 1) (v : Herm n) :
    secondMap E U W (cornerCode U v) = 0 := by
  have hv := corner_inverse hi v
  have he : compress U (unpack d (cornerCode U v)) = unpack n v := by
    exact (unpack_code (compress_hermitian U (unpack_hermitian _))).symm.trans
      (congrArg (unpack n) hv)
  change test E W (unpack d (cornerCode U v) -
    sandwich U (compress U (unpack d (cornerCode U v)))) = 0
  rw [he]
  change test E W (unpack d (code d (sandwich U (unpack n v))) -
    sandwich U (unpack n v)) = 0
  rw [unpack_code (sandwich_hermitian _ (unpack_hermitian _)),sub_self,map_zero]

theorem source_inertia [Fintype V] (hi : Uᴴ*U = 1) (E : V → V → Prop) (W : Frames ℂ d r) (p : ℝ) :
    inertia E U W p + n^2 ≤ d^2 := by
  have hj : Function.Injective (cornerCode U) := by
    exact (show Function.LeftInverse (fun x => code n (compress U (unpack d x)))
      (cornerCode U) from corner_inverse hi).injective
  have hs : LinearMap.range (cornerCode U) ≤ LinearMap.ker (secondMap E U W) := by
    rintro _ ⟨v,rfl⟩
    exact LinearMap.mem_ker.mpr (complementary_zero hi v)
  have hh := Submodule.finrank_mono hs
  rw [LinearMap.finrank_range_of_inj hj,herm_dim] at hh
  have hr := (secondMap E U W).finrank_range_add_finrank_ker
  rw [herm_dim] at hr
  exact (Nat.add_le_add (index_range (firstMap E U W) (secondMap E U W) p) hh).trans_eq hr

end BoundaryDomains.Bounds.Budget
