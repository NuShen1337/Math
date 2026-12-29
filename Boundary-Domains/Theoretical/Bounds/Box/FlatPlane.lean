import Statement.Bounds.Panel.BoxData
import Theoretical.Bounds.Panel.FrontPair

/-! # Normalizing the range projection without taking a square root -/

noncomputable section
namespace BoundaryDomains.Bounds.Panels

open Matrix Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

open Reader
variable {I L J R K : Type} {d s n m : ℕ} {F : Coeff}
  {A B C : Block ℂ d s} {P Q U : Square d} {Z : I → Block ℂ d s}
  {f g : I → Square s}

theorem flat_left (hn : 0 < n) (ha : Aᴴ*A = (n : ℂ) • (1 : Square s)) :
    flat n A * A = A := by
  rw [flat,Matrix.smul_mul,Matrix.mul_assoc,ha,Matrix.mul_smul,Matrix.mul_one,
    inv_smul_smul₀ (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0)]

theorem flat_proj (hn : 0 < n) (ha : Aᴴ*A = (n : ℂ) • (1 : Square s)) :
    IsProjection (flat n A) := by
  constructor
  · simp [flat,conjTranspose_smul]
  · change flat n A * ((n : ℂ)⁻¹ • (A*Aᴴ)) = _
    rw [Matrix.mul_smul,← Matrix.mul_assoc,flat_left hn ha,flat]

theorem flat_rank (hn : 0 < n) (ha : Aᴴ*A = (n : ℂ) • (1 : Square s)) :
    (flat n A).rank = s := by
  apply Nat.cast_injective (R := ℂ)
  rw [← (flat_proj hn ha).trace_eq_rank,flat,trace_smul,trace_mul_comm,ha,trace_smul,
    inv_smul_smul₀ (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0),trace_one,Fintype.card_fin]

theorem flat_field (hf : Entries F A) (n : ℕ) : Entries F (flat n A) := by
  refine (hf.mul hf.star).smul (Coeff.inv ?_)
  simpa using F.rational_scalar (n : ℚ)

end BoundaryDomains.Bounds.Panels
