import Theoretical.Inverse.Calibration.PathSpan

/-! # The projection onto a tree column has one axis of trace -/

noncomputable section
namespace BoundaryDomains.Free

open Finset
open scoped Classical

variable {R I J V W : Type} {d n m k : ℕ} {x y z t δ : ℝ}
variable [Ring R] [StarRing R] {A B C P Q X Y Z U T : R}
open Reader

variable {D : Scale R}
variable {S L : Type} {F G : I → R} {b : ℝ}

variable {f : Frame I J} {M : J → R}

omit [Ring R] [StarRing R] in
theorem Tree.card_ne (a : Tree f) : (a.keep.card:ℂ) ≠ 0 := by
  have ht := card_pos.mpr (show a.keep.Nonempty from ⟨a.base,a.mem⟩)
  exact_mod_cast ht.ne'

theorem Tree.fixes [Algebra ℂ R] (a : Tree f) (hf : Family F) (hu : f.Maps F M) :
    a.projection F M * a.column F M = a.column F M := by
  rw [projection,smul_mul_assoc,mul_assoc,a.gram hf hu,mul_smul_comm,a.right hf hu,
    inv_smul_smul₀ a.card_ne]

theorem Tree.proj [Algebra ℂ R] [StarModule ℂ R] (a : Tree f)
    (hf : Family F) (hu : f.Maps F M) : IsStarProjection (a.projection F M) := by
  rw [isStarProjection_iff']
  constructor
  · conv_lhs => rhs; rw [projection]
    rw [mul_smul_comm,← mul_assoc,a.fixes hf hu,projection]
  · simp only [projection,star_smul,star_mul,star_star,star_inv₀,star_natCast]

theorem Tree.amount [Algebra ℂ R] (a : Tree f) (D : Scale R)
    (hf : Family F) (hu : f.Maps F M) : D.tr (a.projection F M)=D.tr (F a.base) := by
  rw [projection,← smul_mul_assoc,D.cyclic,mul_smul_comm,a.gram hf hu,inv_smul_smul₀ a.card_ne]

theorem Tree.hit [Algebra ℂ R] (a : Tree f) (hf : Family F) (hu : f.Maps F M) :
    X * a.projection F M = 0 ↔ X * a.column F M = 0 := by
  constructor
  · intro h
    rw [← a.fixes hf hu,← mul_assoc,h,zero_mul]
  · intro h
    rw [projection,mul_smul_comm,← mul_assoc,h,zero_mul,smul_zero]

end BoundaryDomains.Free
