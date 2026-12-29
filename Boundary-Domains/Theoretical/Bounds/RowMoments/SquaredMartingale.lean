import Theoretical.Bounds.RowMoments.OrderedCross

/-! # A square-function identity for predictable multipliers -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}
variable {r : A → Fin m} {c : A → ℝ} {f g : Word A → ℝ}

theorem squared_sum (hw : ∀ z, 0 < w z) (F : A → Word A → ℝ)
    (hf : ∀ a, known (past a) (F a)) (s : Finset A) :
    moment w (fun x => (∑ a ∈ s, F a x*signal w a x)^2) =
      ∑ a ∈ s, moment w (fun x => (F a x*signal w a x)^2) := by
  let d := fun a x => F a x*signal w a x
  have h (x : Word A) : (∑ a ∈ s, F a x*signal w a x)^2 =
      ∑ a ∈ s, ∑ b ∈ s, d a x*d b x := by
    rw [sq,Finset.sum_mul]
    simp only [Finset.mul_sum,d]
  simp only [h]
  rw [moment_sum w s (fun a x => ∑ b ∈ s, d a x*d b x)]
  refine sum_congr rfl fun a ha => ?_
  rw [moment_sum w s (fun b x => d a x*d b x),sum_eq_single_of_mem a ha]
  · simp only [sq,d]
  intro b _ hb
  exact distinct_cross hw (Ne.symm hb) (hf a) (hf b)

end BoundaryDomains.Bounds.Local
