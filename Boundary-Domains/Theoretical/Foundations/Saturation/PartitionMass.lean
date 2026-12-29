import Theoretical.Foundations.Saturation.QuestionScore

/-! # A uniform lower bound over supported pairs of questions -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

theorem Arena.total_weight (G : Arena m n) :
    (∑ x, ∑ y, (G.weight x y:ℝ)) = 1 := by
  exact_mod_cast G.total

theorem Arena.weight_nonneg (G : Arena m n) (x y : Fin m) : 0 ≤ (G.weight x y:ℝ) := by
  exact_mod_cast G.nonneg x y

theorem Arena.floor_weight (G : Arena m n) :
    ∃ t : ℝ, 0 < t ∧ ∀ x y, 0 < G.weight x y → t ≤ (G.weight x y:ℝ) := by
  let f : Fin m × Fin m → ℝ := fun u =>
    if 0 < G.weight u.1 u.2 then G.weight u.1 u.2 else 1
  have hf (u) : 0 < f u := by
    unfold f
    split
    · rename_i hu
      exact_mod_cast hu
    · exact one_pos
  let i : Fin m := ⟨0,G.questions⟩
  obtain ⟨u,_,hl⟩ := exists_min_image univ f ⟨(i,i),mem_univ _⟩
  refine ⟨f u,hf u,fun x y hxy => ?_⟩
  simpa only [f,hxy,↓reduceIte] using hl (x,y) (mem_univ _)

theorem Arena.average_le (G : Arena m n)
    (h : ∀ x y, 0 < G.weight x y → G.lossAt M x y ≤ t) : G.loss M ≤ t := by
  calc
    _ ≤ ∑ x, ∑ y, (G.weight x y:ℝ) * t := by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      rcases (G.nonneg x y).eq_or_lt with he|hp
      · rw [← he,Rat.cast_zero,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonneg_left (h _ _ hp) (G.weight_nonneg x y)
    _ = t := by simp only [← sum_mul,G.total_weight,one_mul]

end BoundaryDomains.Saturation
