import Theoretical.Foundations.Correction.CoordinateFrame
import Theoretical.Foundations.Reader.CliqueRank

/-! # A complement and six zeros complete each four-line question -/

noncomputable section
namespace BoundaryDomains.Correction

open Matrix Finset Reader
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k d n s : ℕ} {I : Type} {F : Coeff} {z : ℝ}

variable {A : Question d} {f : Answer → Fin d}

theorem residual_proj (h : Clique A) : IsProjection (1 - ∑ i, A i) :=
  (projection_one d).diff h.projection (Matrix.one_mul _)

theorem residual_left (h : Clique A) (i : Answer) : (1 - ∑ a, A a) * A i = 0 := by
  rw [Matrix.sub_mul,Matrix.one_mul,h.left,sub_self]

theorem residual_right (h : Clique A) (i : Answer) : A i * (1 - ∑ a, A a) = 0 := by
  have he := congrArg Matrix.conjTranspose (residual_left h i)
  rwa [conjTranspose_mul,(h.proj _).hermitian,(residual_proj h).hermitian,conjTranspose_zero] at he

theorem completed_clique (h : Clique A) : Clique (completed A) := by
  constructor
  · rintro (a|i)
    · exact h.proj a
    · rw [completed]
      split
      · exact residual_proj h
      · exact projection_zero _
  · rintro (a|i) (b|j) he
    · exact h.orth a b (by simpa using he)
    · simp [completed,residual_right h]
    · simp [completed,residual_left h]
    · by_cases hi : i = 0
      · have hj : j ≠ 0 := fun hj => he (by subst i j; rfl)
        simp [completed,hj]
      · simp [completed,hi]

theorem completed_full (h : Clique A) : totalRank (completed A) = d := by
  apply (completed_clique h).full_iff.mpr
  rw [Fintype.sum_sum_type]
  simp [completed]

theorem active_clique (hf : Function.Injective f) : Clique (activeLines f) :=
  ⟨fun _ => line_proj _,fun _ _ h => line_orth (hf.ne h)⟩

theorem completed_field (F : Coeff) (f : Answer → Fin d) (i : Fin 7) :
    Entries F (completed (activeLines f) (.inr i)) := by
  rw [completed]
  split
  · exact (Entries.one F).sub (Entries.sum _ fun _ _ => line_field _ _)
  · exact Entries.zero F

end BoundaryDomains.Correction
