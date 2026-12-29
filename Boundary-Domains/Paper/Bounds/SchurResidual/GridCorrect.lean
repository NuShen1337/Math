import Statement.Bounds.SchurResidual.GridTest
import Paper.Bounds.SchurResidual.SchurResidual

/-! # The two tests accept the same digit arrays and return the same rational maximum -/

noncomputable section
namespace BoundaryDomains.Bounds.Schur

open Matrix FiniteTest Finset
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
variable {W : Type} {d b p q D B : ℕ}

theorem digits_embed (c : TriangleGrid.Digits W d b) (w : W) :
    embed (digits c w) = TriangleGrid.matrices c w := by
  ext i j <;> simp [embed,digits,TriangleGrid.matrices]

theorem digits_boxed (c : TriangleGrid.Digits W d b) :
    Boxed b (TriangleGrid.matrices c) := by
  intro w i j
  have h := (c w s(i,j)).isLt
  simp only [TriangleGrid.matrices,of_apply,abs_le]
  omega

variable [Fintype W] (E : W → W → Prop) [DecidableRel E]

theorem grid_accepted (p q : ℕ) (c : TriangleGrid.Digits W d b) :
    gridCheck E p q c = TriangleGrid.accept E p q c := by
  let : Decidable (verified true E b p q 0 (TriangleGrid.matrices c)) := by
    unfold verified IntegralSigns integerTest
    infer_instance
  let : Decidable ((∀ x, IntegralSigns true b (TriangleGrid.matrices c x)) ∧
      (∀ x y, E x y → edgeCheck b p q (TriangleGrid.matrices c x) (TriangleGrid.matrices c y) = true) ∧
      0 ≤ ∑ x, (((TriangleGrid.matrices c x).trace.re : ℤ) : ℚ)) := by
    unfold IntegralSigns
    infer_instance
  apply Bool.eq_iff_iff.mpr
  unfold gridCheck TriangleGrid.accept
  dsimp only
  rw [decide_eq_true_eq,decide_eq_true_eq]
  simp only [verified,edgeCheck,residual_correct,zero_mul]

theorem grid_reward (p q : ℕ) :
    (gridReward E p q : TriangleGrid.Trial W D B → ℚ) = TriangleGrid.reward E p q := by
  funext r
  rw [gridReward,grid_accepted,TriangleGrid.reward]

theorem grid_eq [DecidableEq W] (p q D B : ℕ) :
    gridSearch E p q D B = TriangleGrid.search E p q D B := by
  simp only [gridSearch,grid_reward,TriangleGrid.search,TriangleGrid.samples]

end BoundaryDomains.Bounds.Schur
