import Theoretical.Foundations.Tables.Edge
import Theoretical.Bounds.RankPatterns.SelectRank

/-! # Coordinatewise rank reduction never increases an edge error -/

noncomputable section
namespace BoundaryDomains.Bounds.Patterns

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type} {F : Coeff} {E : V → V → Prop}
  {d n : ℕ} {P Q : Table V d} {A : Square d} {z w : ℝ} {r s : V → ℕ}

theorem reduce_table (hP : Fits F E z P) (h : ∀ i, r i ≤ (P i).rank) :
    ∃ Q : Table V d, Fits F E z Q ∧ (∀ i, (Q i).rank = r i) ∧
      ∀ i j, Q i * Q j = Q i * (P i * P j) * Q j ∧ ‖Q i * Q j‖ ≤ ‖P i * P j‖ := by
  choose Q hq hf hr hl ht using fun i => select_rank (hP.proj i) (hP.coeff i) (h i)
  have he (i j : V) : Q i * Q j = Q i * (P i * P j) * Q j := by
    rw [← Matrix.mul_assoc,ht,Matrix.mul_assoc,hl]
  have hb (i j : V) : ‖Q i * Q j‖ ≤ ‖P i * P j‖ := by
    rw [he]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (hq j).norm_le_one).trans ?_)
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hq i).norm_le_one)
  exact ⟨Q,⟨hq,hf,fun i j e => (hb i j).trans (hP.edge i j e)⟩,hr,fun i j => ⟨he i j,hb i j⟩⟩

theorem downward (hr : r ∈ feasible F E d z) (h : s ≤ r) :
    s ∈ feasible F E d z := by
  obtain ⟨P,hP,hp⟩ := hr
  obtain ⟨Q,hQ,hq,_⟩ := reduce_table (r := s) hP fun i => by rw [hp]; exact h i
  exact ⟨Q,hQ,hq⟩

theorem rank_box (hr : r ∈ feasible F E d z) (i : V) : r i ≤ d := by
  obtain ⟨P,_,hP⟩ := hr
  rw [← hP]
  simpa using (P i).rank_le_card_height

theorem within_one (F : Coeff) (E : V → V → Prop) (h : ∀ i, r i ≤ d) :
    r ∈ feasible F E d 1 := by
  let P : Table V d := fun _ => 1
  have hp : Fits F E 1 P := by
    refine ⟨fun _ => projection_one _,?_,?_⟩
    · intro _ i j
      change F.admits ((1:Square d) i j)
      rw [Matrix.one_apply]
      split
      · exact F.one
      · exact F.zero
    · intro _ _ _
      simpa [P] using (projection_one d).norm_le_one
  obtain ⟨Q,hQ,hq,_⟩ := reduce_table (r := r) hp fun i => by simpa [P] using h i
  exact ⟨Q,hQ,hq⟩

end BoundaryDomains.Bounds.Patterns
