import Theoretical.Bounds.EdgeCapacity.ScaledGram
import Statement.Bounds.Panel.BoxData

/-! # Reading a squared residual from the two unnormalized columns -/

noncomputable section
namespace BoundaryDomains.Bounds.Capacity

open Matrix Finset Panels
open scoped Classical Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {V I J L : Type} {b k s d n p t r m q : ℕ} {F : Coeff} {G : V → V → Prop}
  {X Y A B : Block ℂ d s} {P Q U H : Square d} {M C E : Square s} {x y η : ℝ}

theorem raw_overlap (A B : Block ℂ d s) :
    A*Aᴴ * (B*Bᴴ) * (A*Aᴴ) = A * ((Aᴴ*B)*(Aᴴ*B)ᴴ) * Aᴴ := by
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem scale_identity (ht : 0 < t) (hk : 0 < k) :
    ((delta t k : ℂ)⁻¹) * ((t : ℂ)⁻¹ * (((t+1 : ℕ) : ℂ)⁻¹ * ((t : ℂ)⁻¹ * ((16 : ℂ)*16)))) =
      (t : ℂ)⁻¹ * ((k : ℂ)⁻¹ * (k : ℂ)⁻¹) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hs : (t : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_pos t).ne'
  unfold delta
  push_cast
  field_simp

theorem compression_gram (ht : 0 < t) (hk : 0 < k) (he : Aᴴ*B = (16 : ℂ) • M) :
    compress t k (flat t A) (flat (t+1) B) = restrictTo t A (normalizedSquare k M) := by
  simp only [compress,flat,Matrix.smul_mul,Matrix.mul_smul,raw_overlap,he,conjTranspose_smul,
    restrictTo,normalizedSquare,shrink,star_inv₀,star_natCast,star_ofNat,smul_smul]
  congr 1
  convert scale_identity ht hk using 1
  ring

end BoundaryDomains.Bounds.Capacity
