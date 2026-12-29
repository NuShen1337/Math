import Theoretical.Foundations.Coefficients.Alignment
import Theoretical.Inverse.RewardModel.PlaceBlocks

/-! # A common unitary satisfying every prescribed column block -/

noncomputable section
namespace BoundaryDomains.Payment

open Free Finset Matrix Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} {d n m k q : ℕ} {x y z t δ : ℝ} {F : Coeff}
  {A B P Q X Y Z U V H : Square d} {G : Game n q}

theorem align_blocks [Fintype I] (f g : I → Block ℂ m d)
    (hf : ∀ i, Entries F (f i)) (hg : ∀ i, Entries F (g i))
    (he : ∀ i j, (f i)ᴴ*f j = (g i)ᴴ*g j) :
    ∃ U : Square m, U ∈ unitary (Square m) ∧ Entries F U ∧ ∀ i, U*f i=g i := by
  let X : Matrix (Fin m) (I × Fin d) ℂ := Matrix.of fun a p => f p.1 a p.2
  let Y : Matrix (Fin m) (I × Fin d) ℂ := Matrix.of fun a p => g p.1 a p.2
  have hv : Xᴴ*X=Yᴴ*Y := by
    ext a b
    simpa only [X,Y,Matrix.mul_apply,conjTranspose_apply,Matrix.of_apply] using
      congrArg (fun M : Square d => M a.2 b.2) (he a.1 b.1)
  obtain ⟨U,hU,h⟩ := Alignment.align (F:=F) (A:=X) (B:=Y) (fun i p => hf p.1 i p.2)
    (fun i p => hg p.1 i p.2) hv
  refine ⟨U.val,U.property,hU,?_⟩
  intro i
  ext a b
  simpa only [X,Y,Matrix.mul_apply,Matrix.of_apply] using
    congrArg (fun M : Matrix (Fin m) (I × Fin d) ℂ => M a (i,b)) h

theorem slot_product (i j : Fin m) (A B : Square d) :
    (slot d i * A)ᴴ * (slot d j * B) = if i=j then Aᴴ*B else 0 := by
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (slot d i)ᴴ,slot_ortho]
  split <;> simp

theorem pair_product (i j k l : Fin m) (A B C D : Square d)
    (h : i ≠ l) (g : j ≠ k) :
    (slot d i * A+slot d j*B)ᴴ * (slot d k*C+slot d l*D) =
      (if i=k then Aᴴ*C else 0) + (if j=l then Bᴴ*D else 0) := by
  simp only [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,slot_product,
    ite_eq_right h,ite_eq_right g,add_zero,zero_add]

end BoundaryDomains.Payment
