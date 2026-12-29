import Theoretical.Bounds.LengthForms.LineSplit

/-! # Adding two orthogonal summands with prescribed lengths -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

theorem scale_line (h : Column F P U x) (hy : F.admits y) :
    Column F P (y • U) (star y*y*x) := by
  refine ⟨fun i j => Coeff.mul hy (h.field i j),?_,?_⟩
  · rw [Matrix.mul_smul,h.resides]
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,h.length,smul_smul,smul_smul]

theorem add_line (h : Column F P U x) (hq : Remaining F P Q U)
    (hw : Column F Q W y) : Column F P (U+W) (x+y) := by
  have ho : Uᴴ*W = 0 := by rw [← hw.resides,← Matrix.mul_assoc,hq.orth,Matrix.zero_mul]
  have ho' : Wᴴ*U = 0 := by simpa using congrArg conjTranspose ho
  have he : P*W = W := by rw [← hw.resides,← Matrix.mul_assoc,hq.inside]
  refine ⟨fun i j => Coeff.add (h.field i j) (hw.field i j),?_,?_⟩
  · rw [Matrix.mul_add,h.resides,he]
  rw [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,ho,ho',
    add_zero,zero_add,h.length,hw.length,add_smul]

theorem add_scaled (h : Column F P U x) (hq : Remaining F P Q U)
    (hw : Column F Q W y) (hz : F.admits z) :
    Column F P (z • U+W) (star z*z*x+y) := by
  have hr : Remaining F P Q (z • U) :=
    ⟨hq.proj,hq.field,hq.inside,by rw [conjTranspose_smul,Matrix.smul_mul,hq.orth,smul_zero],
      hq.rank⟩
  exact add_line (scale_line h hz) hr hw

end BoundaryDomains.Bounds.Bag
