import Theoretical.Foundations.Reader.AxisBases
import Paper.Foundations.Reader.BinarySpectral

/-! # Exchanging basis blocks inside the four-axis support -/

noncomputable section
namespace BoundaryDomains.Reader

open Matrix
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {d m : ℕ} {K A B C P Q U : Square d}
variable {R S : Question d} {c e : Cell} {g : Grid d}
variable {Z : Answer → Block ℂ d m}

theorem Bases.cross (h : Bases R Z) (hr : Resolution K R) (i j : Answer) :
    R i * Z j = if i = j then Z i else 0 := by
  rw [← h.span,Matrix.mul_assoc,h.gram hr]
  split <;> simp

theorem Bases.first (h : Bases R Z) (hr : Resolution K R) (i : Answer) :
    sign R .fst * Z i = if i.1 then -Z i else Z i := by
  rcases i with ⟨_|_,_|_⟩ <;>
    simp [sign,event,position,Matrix.sub_mul,Matrix.add_mul,h.cross hr]

theorem Bases.second (h : Bases R Z) (hr : Resolution K R) (i : Answer) :
    sign R .snd * Z i = if i.2 then -Z i else Z i := by
  rcases i with ⟨_|_,_|_⟩ <;>
    simp [sign,event,position,Matrix.sub_mul,Matrix.add_mul,h.cross hr]

theorem Bases.act (h : Bases R Z) (hr : Resolution K R) (p : Answer → Answer) (i : Answer) :
    shift Z p * Z i = Z (p i) := by
  rcases i with ⟨_|_,_|_⟩ <;>
    simp [shift,total,Matrix.add_mul,Matrix.mul_assoc,h.gram hr]

theorem Bases.shift_left (h : Bases R Z) (hr : Resolution K R) (p : Answer → Answer) :
    K * shift Z p = shift Z p := by
  simp only [shift,total,Matrix.mul_add,← Matrix.mul_assoc,h.cover hr]

theorem Bases.shift_right (h : Bases R Z) (hr : Resolution K R) (p : Answer → Answer) :
    shift Z p * K = shift Z p := by
  have ht (i) : (Z i)ᴴ * K = (Z i)ᴴ := by
    have he := congrArg Matrix.conjTranspose (h.cover hr i)
    rwa [conjTranspose_mul,hr.proj_total.hermitian] at he
  simp only [shift,total,Matrix.add_mul,Matrix.mul_assoc,ht]

theorem Bases.shift_squared (h : Bases R Z) (hr : Resolution K R) (p : Answer → Answer)
    (hp : Function.Involutive p) : shift Z p * shift Z p = K := by
  refine h.ext hr (by rw [Matrix.mul_assoc,h.shift_right hr]) hr.proj_total.idem fun i => ?_
  rw [Matrix.mul_assoc,h.act hr,h.act hr,hp,h.cover hr]

theorem Bases.shift_symmetry (h : Bases R Z) (hr : Resolution K R) (p : Answer → Answer)
    (hp : Function.Involutive p) : Symmetry K (shift Z p) := by
  refine ⟨hr.proj_total,?_,h.shift_left hr p,h.shift_right hr p,h.shift_squared hr p hp⟩
  have ht := congrArg Matrix.conjTranspose (h.shift_left hr p)
  rw [conjTranspose_mul,hr.proj_total.hermitian] at ht
  refine h.ext hr ht (h.shift_right hr p) fun i => ?_
  have h' : (shift Z p)ᴴ * shift Z p = K := by
    refine h.ext hr (by rw [Matrix.mul_assoc,h.shift_right hr]) hr.proj_total.idem ?_
    intro j
    rw [Matrix.mul_assoc,h.act hr,h.cover hr]
    simp only [shift,total,conjTranspose_add,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.add_mul,Matrix.mul_assoc,h.gram hr,hp.injective.eq_iff]
    rcases j with ⟨_|_,_|_⟩ <;> simp
  calc
    _ = (shift Z p)ᴴ * (shift Z p * Z (p i)) := by rw [h.act hr,hp]
    _ = _ := by rw [← Matrix.mul_assoc,h',h.cover hr,h.act hr]

end BoundaryDomains.Reader
