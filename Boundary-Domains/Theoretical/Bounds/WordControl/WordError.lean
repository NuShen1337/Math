import Statement.Bounds.WordControl.SeriesTest
import Theoretical.Foundations.Tables.Compactness

/-! # The telescoping norm bound for one word -/

noncomputable section
namespace BoundaryDomains.Bounds.Words

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator

variable {V I J : Type} {d : ℕ} {P T : Table V d} {h z : ℝ}

theorem letter_eq (hP : ∀ v, IsProjection (P v)) (x : V × Bool) :
    letter P x = P x.1 := by
  simp [letter,(hP x.1).hermitian]

theorem word_norm (hd : 0 < d) (hP : ∀ v, IsProjection (P v)) (w : List (V × Bool)) :
    ‖word P w‖ ≤ 1 := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  induction w with
  | nil => simp [word]
  | cons x w ih =>
    rw [show word P (x::w) = P x.1 * word P w by simp [word,letter_eq hP]]
    exact (norm_mul_le _ _).trans ((mul_le_mul (hP x.1).norm_le_one ih
      (norm_nonneg _) zero_le_one).trans (by simp))

theorem word_error (hd : 0 < d) (hP : ∀ v, IsProjection (P v))
    (hT : ∀ v, IsProjection (T v)) (he : ∀ v, ‖P v-T v‖ ≤ h) (w : List (V × Bool)) :
    ‖word P w-word T w‖ ≤ w.length*h := by
  induction w with
  | nil => simp [word]
  | cons x w ih =>
    have hw : word P (x::w) - word T (x::w) =
        (P x.1 - T x.1) * word P w + T x.1 * (word P w - word T w) := by
      rw [Matrix.sub_mul,Matrix.mul_sub,sub_add_sub_cancel]
      simp [word,letter_eq hP,letter_eq hT]
    rw [hw,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm ((w.length:ℝ)*h) h]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · apply (norm_mul_le _ _).trans
      exact (mul_le_of_le_one_right (norm_nonneg _) (word_norm hd hP w)).trans (he x.1)
    · apply (norm_mul_le _ _).trans
      exact (mul_le_of_le_one_left (norm_nonneg _) (hT x.1).norm_le_one).trans ih

end BoundaryDomains.Bounds.Words
