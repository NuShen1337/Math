import Theoretical.Foundations.FiberWindow.ImageBound

/-! # Testing a span after adjoining one orthogonal summand -/

noncomputable section
namespace BoundaryDomains.Flips

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {d n L : ℕ} {z t : ℝ} {F : Coeff} {A B P Q : Square d}

open Saturation

variable {s : Finset V} {i : V} {M N : Table V d}

theorem span_bound_step {m w u v : ℝ} (hu : z < 1) (hz : m*z < 1)
    (hw : w ≤ v+u) (hv : v ≤ t)
    (hr : (1-(m-1)*(z/(1-z)))*u ≤ m*((1+z)*t/(1-z))) :
    (1-m*z)*w ≤ (m+1)*t := by
  have hr' : (1-m*z)*u ≤ m*((1+z)*t) := by
    have h₁ : 0 < 1-z := sub_pos.mpr hu
    field_simp at hr
    linarith
  have he := mul_le_mul_of_nonneg_left (hw.trans (add_le_add_left hv _))
    (sub_nonneg.mpr hz.le)
  linarith only [he,hr']

theorem bound_extension (h : Controlled (insert i s) M z)
    (hi : i ∉ s) (hz : 0 ≤ z) (hu : z < 1) (hs : (s.card:ℝ)*z < 1)
    (hq : IsProjection Q) (ho : Q*M i = 0)
    (hx : ∀ j ∈ s, ImageOf (M i) (M j) (N j) z)
    (hb : ∀ (A : Square d) (t : ℝ), 0 ≤ t → (∀ j ∈ s, ‖N j*A‖^2 ≤ t) →
      (1-((s.card:ℝ)-1)*(z/(1-z)))*‖Q*A‖^2 ≤ s.card*t)
    (A : Square d) (t : ℝ) (ht : 0 ≤ t) (ha : ∀ j ∈ insert i s, ‖M j*A‖^2 ≤ t) :
    (1-(((insert i s).card:ℝ)-1)*z)*‖(M i+Q)*A‖^2 ≤ (insert i s).card*t := by
  rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  have he := ha i (mem_insert_self _ _)
  refine span_bound_step hu hs (span_test_sum hq ho A) he (hb _ _ ?_ ?_)
  · exact div_nonneg (by positivity) (sub_nonneg.mpr hu.le)
  intro j hj
  exact image_test (hx j hj) (h.proj _ (mem_insert_of_mem hj))
    (h.proj i (mem_insert_self _ _)) hz hu ht (ha j (mem_insert_of_mem hj)) he

end BoundaryDomains.Flips
