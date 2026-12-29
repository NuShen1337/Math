import Statement.Bounds.Binary.RevealData

/-! # Linearity and order of unnormalized finite expectations -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}
variable {r : A → Fin m} {c : A → ℝ} {f g : Word A → ℝ}

theorem moment_add (w : Weight A) (f g : Word A → ℝ) :
    moment w (fun x => f x+g x) = moment w f+moment w g := by
  simp only [moment,mul_add,sum_add_distrib]

theorem moment_scale (w : Weight A) (t : ℝ) (f : Word A → ℝ) :
    moment w (fun x => t*f x) = t*moment w f := by
  simp only [moment,Finset.mul_sum,mul_left_comm t]

theorem moment_const (w : Weight A) (t : ℝ) : moment w (fun _ => t) = t * mass w := by
  rw [moment,← Finset.sum_mul,mul_comm]
  rfl

theorem moment_le (hw : ∀ z, 0 < w z) (h : ∀ x, f x ≤ g x) : moment w f ≤ moment w g := by
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hw x).le

theorem moment_sum {E : Type} (w : Weight A) (s : Finset E) (F : E → Word A → ℝ) :
    moment w (fun x => ∑ a ∈ s, F a x) = ∑ a ∈ s, moment w (F a) := by
  simp only [moment,Finset.mul_sum]
  exact sum_comm

theorem row_mass (hn : normalized r c) : (∑ a, (c a)^2) = m := by
  calc
    _ = ∑ a, ∑ i : Fin m, (if r a = i then c a else 0)^2 := by
      simp [ite_pow]
    _ = m := by rw [Finset.sum_comm]; unfold normalized at hn; simp only [hn]; simp

end BoundaryDomains.Bounds.Local
