import Theoretical.Bounds.Obstruction.LastColumn
import Theoretical.Bounds.Obstruction.SevenLengths

/-! # The coordinate obstruction in a complement of arbitrary codimension -/

noncomputable section
namespace BoundaryDomains.Bounds.Bag

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical ComplexOrder ComplexConjugate

variable {F : Coeff} {d k m n r : ℕ} {x y z t : ℂ} {a b c : ℚ}
  {A P Q : Square d} {U W Y : Block ℂ d 1}

theorem last_coordinates {B : Block ℂ d n} (hb : Entries F B) (hz : Entries F U)
    (hi : Bᴴ*B = 1) (ho : Bᴴ*U = 0) (hu : Uᴴ*U = (7:ℂ) • (1 : Square 1)) :
    n+1+extra F ≤ d := by
  have hn : n ≤ d := by
    have h := B.rank_le_card_height
    rw [← Matrix.rank_conjTranspose_mul_self,hi,Matrix.rank_one,Fintype.card_fin,
      Fintype.card_fin] at h
    exact h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨T,ht,he⟩ := last_column hb hz hi ho
  have := length_seven ht (he.trans hu)
  omega

theorem scaled_obstruction {B : Block ℂ d n} (hb : Entries F B) (hz : Entries F U)
    (hi : Bᴴ*B = 1) (ho : Bᴴ*U = 0) (hu : Uᴴ*U = x • (1 : Square 1))
    (hy : F.admits y) (hc : star y*y*x = 7) : n+1+extra F ≤ d := by
  apply last_coordinates (U:=y • U) hb (fun i j => Coeff.mul hy (hz i j)) hi
  · rw [Matrix.mul_smul,ho,smul_zero]
  rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,hu,smul_smul,smul_smul,hc]

end BoundaryDomains.Bounds.Bag
