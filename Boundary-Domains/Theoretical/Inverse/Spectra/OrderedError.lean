import Theoretical.Inverse.Spectra.OrderedPair

/-! # Spectral stability under arbitrary unitary conjugation -/

noncomputable section
namespace BoundaryDomains.Ordered

open Matrix Unitary
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d : ℕ} {A B P Q R : Square d} {U V : unitary (Square d)} {a b : Fin d → ℝ}

theorem form_norm_le {t : ℝ} (ha : Monotone a) (hb : Monotone b)
    (h : ‖form U a - form V b‖ ≤ t) (i : Fin d) :
    a i ≤ b i + t := by
  have hs : IsSelfAdjoint (form U a - form V b) := by
    rw [IsSelfAdjoint,star_sub,star_eq_conjTranspose,star_eq_conjTranspose,form_star,form_star]
  have hl : form U a - form V b ≤ t • (1 : Square d) := by
    apply (IsSelfAdjoint.le_algebraMap_norm_self _ hs).trans
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_le_smul_of_nonneg_right h zero_le_one
  apply sorted_le (U := U) (V := V) ha
    (show Monotone (fun i => b i + t) from fun _ _ hi => add_le_add_left (hb hi) _) _ i
  rw [form_add,form_const,add_comm]
  exact sub_le_iff_le_add.mp hl

theorem compare_lists (W : unitary (Square d)) (ha : Monotone a) (hb : Monotone b)
    (hA : A = form U a) (hB : B = form V b) {t : ℝ}
    (h : ‖W.val * A * star W.val - B‖ ≤ t) (i : Fin d) :
    a i ≤ b i + t ∧ b i ≤ a i + t := by
  rw [hA,hB,form_change] at h
  exact ⟨form_norm_le ha hb h i, form_norm_le hb ha (by rw [norm_sub_rev]; exact h) i⟩

end BoundaryDomains.Ordered
