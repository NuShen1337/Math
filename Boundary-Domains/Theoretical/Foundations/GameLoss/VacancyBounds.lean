import Theoretical.Foundations.GameLoss.VacancyRows

/-! # Two distinct questions can spend at most the total vacancy -/

noncomputable section
namespace BoundaryDomains.Saturation

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {I V W : Type} {d m n k p : ℕ} {z t ε r : ℝ} {F : Coeff}
variable {A B C D E P Q R T : Square d} {X : SimpleGraph V} {Y : SimpleGraph W}

open Reader

variable {G : Arena m n} {M : Strategy m n d} {L : Table (Node m n) d}
variable {x y : Fin m} {a b : Fin n}

open Bounds

variable {N K : Strategy m n d}

theorem two_vacancies (N : Strategy m n d) (hxy : x ≠ y) :
    vacancy (N x) + vacancy (N y) ≤ ∑ i, vacancy (N i) := by
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun i => vacancy (N i))
    (subset_univ ({x,y} : Finset (Fin m))) (fun _ _ _ => vacancy_nonneg _)
  simpa only [sum_pair hxy] using hs

theorem Patched.two_missing (hr : Patched L N z) (hp : IsProjection (L none))
    (hxy : x ≠ y) : vacancy (N x) + vacancy (N y) ≤ missing L := by
  rw [hr.missing_eq hp]
  exact (two_vacancies N hxy).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem Patched.anchor_missing (hr : Patched L N z) (hp : IsProjection (L none))
    (x : Fin m) : ((1-L none).rank:ℝ) + vacancy (N x) ≤ missing L := by
  rw [hr.missing_eq hp]
  exact add_le_add (le_refl _) (single_le_sum (f := fun i => vacancy (N i))
    (fun _ _ => vacancy_nonneg _) (mem_univ x))

end BoundaryDomains.Saturation
