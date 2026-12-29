import Theoretical.Bounds.ExactTests.SingularShift

/-! # Feasibility at a minimum rank and independence on its support -/

noncomputable section
namespace BoundaryDomains.Bounds.Reduction

open Matrix Module Unitary
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {d m n q : ℕ} {A B H : Block K d d}
variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem restricted_zero (L : Block K d d →ₗ[ℝ] E)
    (hmin : ∀ B : Block K d d, B.PosSemidef → L B = L A → A.rank ≤ B.rank)
    {X : Block K d A.rank} (hx : A = X*Xᴴ)
    (H : Block K A.rank A.rank) (hh : H.IsHermitian)
    (hz : L (X*H*Xᴴ) = 0) : H = 0 := by
  by_contra hn
  obtain ⟨c,hp,hr⟩ := singular_shift hh hn
  let D := 1 - c • H
  have he : L (X*D*Xᴴ) = L A := by
    unfold D
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul,
      map_sub,map_smul,hz,smul_zero,sub_zero,← hx]
  have h := hmin _ (hp.mul_mul_conjTranspose_same X) he
  exact (not_le_of_gt hr) (h.trans
    ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)))

theorem minimal_support (L : Block K d d →ₗ[ℝ] E) (ha : A.PosSemidef) :
    ∃ B : Block K d d, B.PosSemidef ∧ L B = L A ∧ B.rank ≤ A.rank ∧
      ∃ T : Block K B.rank B.rank →ₗ[ℝ] E,
        ∀ H, H.IsHermitian → T H = 0 → H = 0 := by
  classical
  let S := fun n : ℕ => ∃ B : Block K d d, B.PosSemidef ∧ L B = L A ∧ B.rank = n
  have hs : ∃ n, S n := ⟨A.rank,A,ha,rfl,rfl⟩
  obtain ⟨B,hb,hL,hr⟩ := Nat.find_spec hs
  have hmin (C : Block K d d) (hc : C.PosSemidef) (he : L C = L B) : B.rank ≤ C.rank :=
    hr.trans_le (Nat.find_min' hs (show S C.rank from ⟨C,hc,he.trans hL,rfl⟩))
  obtain ⟨X,hx⟩ := rank_factor hb
  let T : Block K B.rank B.rank →ₗ[ℝ] E := {
    toFun H := L (X*H*Xᴴ)
    map_add' := by intros; rw [Matrix.mul_add,Matrix.add_mul,map_add]
    map_smul' := by intros; rw [Matrix.mul_smul,Matrix.smul_mul,map_smul]; rfl }
  exact ⟨B,hb,hL,hmin A ha hL.symm,T,restricted_zero L hmin hx⟩

end BoundaryDomains.Bounds.Reduction
