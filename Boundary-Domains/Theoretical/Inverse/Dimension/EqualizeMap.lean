import Theoretical.Inverse.Dimension.PartialMap

/-! # Extension of a partial isometry on two orthogonal complements -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}

variable {E F : R}

omit [StarRing R] in
theorem kill (h : X*A=X) (g : B*Y=Y) (e : A*B=0) : X*Y=0 := by
  rw [← h,← g,mul_assoc,← mul_assoc A,e,zero_mul,mul_zero]

theorem Between.add (h : Between P Q U) (g : Between E F T)
    (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (he : IsStarProjection E) (hf : IsStarProjection F)
    (ha : P*E=0) (hb : Q*F=0) : Between (P+E) (Q+F) (U+T) := by
  have hs := rev hp he ha
  have ht := rev hq hf hb
  constructor
  · rw [star_add,add_mul,mul_add,mul_add,h.left,g.left,kill h.symm.src g.tgt hb,
      kill g.symm.src h.tgt ht,add_zero,zero_add]
  · rw [star_add,add_mul,mul_add,mul_add,h.right,g.right,kill h.src g.symm.tgt ha,
      kill g.src h.symm.tgt hs,add_zero,zero_add]
  · rw [add_mul,mul_add,mul_add,h.src,g.src,kill h.src (sq he) ha,
      kill g.src (sq hp) hs,add_zero,zero_add]
  · rw [add_mul,mul_add,mul_add,h.tgt,g.tgt,kill (sq hq) g.tgt hb,
      kill (sq hf) h.tgt ht,add_zero,zero_add]

theorem Scale.extend (D : Scale R) (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (he : IsStarProjection E) (hf : IsStarProjection F) (h : Between E F U)
    (ha : P*E=E) (hb : Q*F=F) (hc : D.tr P=D.tr Q) :
    ∃ T, Between P Q T ∧ T*E=U := by
  have hl := he.sub_of_mul_eq_right hp ha
  have hr := hf.sub_of_mul_eq_right hq hb
  have hd : D.tr E = D.tr F := by rw [← h.left,D.cyclic,h.right]
  obtain ⟨V,hv⟩ := D.transport hl hr (by rw [map_sub,map_sub,hc,hd])
  have hx : E*(P-E)=0 := by rw [mul_sub,flip hp he ha,sq he,sub_self]
  have hy : F*(Q-F)=0 := by rw [mul_sub,flip hq hf hb,sq hf,sub_self]
  have hw := h.add hv he hf hl hr hx hy
  rw [add_comm E,sub_add_cancel,add_comm F,sub_add_cancel] at hw
  exact ⟨_,hw,by rw [add_mul,h.src,kill hv.src (sq he) (rev he hl hx),add_zero]⟩

end BoundaryDomains.Free
