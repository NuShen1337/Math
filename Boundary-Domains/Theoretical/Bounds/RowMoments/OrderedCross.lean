import Theoretical.Bounds.Binary.PastOrder
import Theoretical.Bounds.Binary.ParentWeights
import Theoretical.Bounds.Binary.RevealSum

/-! # Orthogonality of different revealed bits with predictable multipliers -/

noncomputable section
namespace BoundaryDomains.Bounds.Local

open Finset Real
open scoped Classical

variable {A : Type} [Fintype A] {a b : A} {x y : A → Bool} {S : Finset A}
variable {w p : (A → Bool) → ℝ} {N m k K Δ : ℕ} {u v t : ℝ}
variable {r : A → Fin m} {c : A → ℝ} {f g : Word A → ℝ}

theorem ordered_cross (hw : ∀ z, 0 < w z) (h : idx a < idx b)
    (hf : known (past a) f) (hg : known (past b) g) :
    moment w (fun x => f x*signal w a x*(g x*signal w b x)) = 0 := by
  simp only [← mul_assoc]
  refine centered hw b ?_
  intro x y hxy
  dsimp only
  rw [earlier h hf x y hxy,earlier_signal w h x y hxy,hg x y hxy]

theorem distinct_cross (hw : ∀ z, 0 < w z) (h : a ≠ b)
    (hf : known (past a) f) (hg : known (past b) g) :
    moment w (fun x => f x*signal w a x*(g x*signal w b x)) = 0 := by
  rcases lt_or_gt_of_ne (show idx a ≠ idx b from fun e => h (idx_inj e)) with k|k
  · exact ordered_cross hw k hf hg
  simp_rw [mul_comm (f _ * _)]
  exact ordered_cross hw k hg hf

theorem predictable_prior (r : A → Fin m) (c : A → ℝ) (w : Weight A) (a : A) :
    known (past a) (prior r c w a) := by
  intro x y h
  unfold prior running
  exact sum_congr rfl fun b hb => by rw [earlier_signal w (mem_past.mp hb) x y h]

theorem predictable_slope (r : A → Fin m) (c : A → ℝ) (w : Weight A) (a : A) :
    known (past a) (slope r c w a) := by
  intro x y h
  unfold slope
  rw [predictable_prior r c w a x y h,predictable_bias w a x y h]

end BoundaryDomains.Bounds.Local
