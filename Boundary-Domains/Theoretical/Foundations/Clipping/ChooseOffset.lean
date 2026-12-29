import Statement.Foundations.Clipping.UnionData

/-! # Choosing the two positive branch sizes by integer arithmetic -/

noncomputable section
namespace BoundaryDomains.Clip

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W U : Type} {G : SimpleGraph V} {H : SimpleGraph W} {F : Coeff}
variable {k m n d s B : ℕ} {z t : ℝ}

theorem choose_sizes (hb : 1 ≤ B) (v N : ℕ) (p : ℤ) :
    ∃ k m : ℕ, 1 ≤ k ∧ 1 ≤ m ∧ v + k*(B-1) ≤ m ∧
      (m:ℝ) = p + (N:ℝ) + (k:ℝ)*B := by
  let k := v+1+(-p).toNat
  let m := v+1+p.toNat+N+k*(B-1)
  have he : (p:ℝ) = (p.toNat:ℝ) - ((-p).toNat:ℝ) := by
    exact_mod_cast (show p = (p.toNat:ℤ) - ((-p).toNat:ℤ) by omega)
  refine ⟨k,m,by unfold k; omega,by unfold m; omega,by unfold m; omega,?_⟩
  unfold m
  rw [he,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hb]
  unfold k
  push_cast
  ring

end BoundaryDomains.Clip
