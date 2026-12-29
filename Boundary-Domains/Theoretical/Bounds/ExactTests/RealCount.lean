import Theoretical.Bounds.ExactTests.ExactGram

/-! # Two symmetric matrices store one square matrix and one diagonal -/

noncomputable section
namespace BoundaryDomains.Bounds.Reduction

open Matrix Module Unitary
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {K : Type} [RCLike K] {d m n q : ℕ} {A B H : Block K d d}
variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

theorem symmetric_count (T : Block ℝ m m →ₗ[ℝ] E)
    (h : ∀ H, H.IsHermitian → T H = 0 → H = 0) :
    m*(m+1) ≤ 2*finrank ℝ E := by
  let U : (Block ℝ m m × (Fin m → ℝ)) →ₗ[ℝ] Block ℝ m m := {
    toFun p := Matrix.of fun i j => p.1 (min i j) (max i j)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  let V : (Block ℝ m m × (Fin m → ℝ)) →ₗ[ℝ] Block ℝ m m := {
    toFun p := Matrix.of fun i j => if i = j then p.2 i else p.1 (max i j) (min i j)
    map_add' := by intros; ext i j; simp only [Matrix.add_apply,of_apply]; split <;> rfl
    map_smul' := by intros; ext i j; simp only [Matrix.smul_apply,of_apply]; split <;> rfl }
  have ue (x i j) : U x i j = x.1 (min i j) (max i j) := rfl
  have ve (x i j) : V x i j = if i=j then x.2 i else x.1 (max i j) (min i j) := rfl
  have hu (x) : (U x).IsHermitian := by
    ext i j
    simp [ue,min_comm,max_comm]
  have hv (x) : (V x).IsHermitian := by
    ext i j
    by_cases h : i=j
    · subst j; simp [ve]
    · simp [ve,h,Ne.symm h,max_comm,min_comm]
  let W := (T.comp U).prod (T.comp V)
  have hi : Function.Injective W := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro p hp
    have hU := h _ (hu p) (congrArg Prod.fst hp)
    have hV := h _ (hv p) (congrArg Prod.snd hp)
    refine Prod.ext (Matrix.ext fun i j => ?_) (funext fun i => ?_)
    · rcases le_or_gt i j with he|he
      · simpa [ue,min_eq_left he,max_eq_right he] using congrFun (congrFun hU i) j
      · simpa [ve,he.ne',min_eq_right he.le,max_eq_left he.le] using congrFun (congrFun hV i) j
    · simpa [ve] using congrFun (congrFun hV i) i
  have hc := LinearMap.finrank_le_finrank_of_injective hi
  simp [finrank_prod,finrank_matrix] at hc
  rw [Nat.mul_add,Nat.mul_one,two_mul]
  exact hc

end BoundaryDomains.Bounds.Reduction
