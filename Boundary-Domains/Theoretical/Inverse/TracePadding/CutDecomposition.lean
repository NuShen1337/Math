import Statement.Inverse.TracePadding.SpectralTotal

/-! # Reconstructing a scalar trace from finitely many strict cuts -/

noncomputable section
namespace BoundaryDomains.Program

open Finset Filter Topology Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {V : Type*} {d k m n : ℕ} {F : Coeff}
variable {A : Square d} {B : Square m} {Y : Square n}

theorem below_support (s : Finset ℝ) (t : ℝ) :
    ∃ q < t, ∀ x ∈ s, q < x → t ≤ x := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨a,ha⟩ := exists_lt t
    exact ⟨a,ha,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨a,ha,he⟩ := ih
    by_cases h : x < t
    · refine ⟨max x a,max_lt h ha,?_⟩
      intro y hy hu
      rcases mem_insert.mp hy with rfl|hy
      · exact (not_lt_of_ge (le_max_left _ _) hu).elim
      exact he _ hy (lt_of_le_of_lt (le_max_right _ _) hu)
    refine ⟨a,ha,?_⟩
    intro y hy hu
    rcases mem_insert.mp hy with rfl|hy
    · exact not_lt.mp h
    exact he _ hy hu

theorem cut_expansion {s : Finset ℝ} {q : ℝ → ℝ} (hq : ∀ t, q t < t)
    (hr : ∀ t, ∀ x ∈ s, q t < x → t ≤ x) {x : ℝ} (hx : x ∈ s) (f : ℝ → ℝ) :
    f x = ∑ t ∈ s, f t * (aboveAt (q t) x - aboveAt t x) := by
  rw [sum_eq_single_of_mem x hx]
  · simp [aboveAt,hq]
  intro y _ hn
  rcases lt_or_gt_of_ne hn with hl|hu
  · simp [aboveAt,hl,(hq y).trans hl]
  have h : ¬ q y < x := fun he => (not_le_of_gt hu) (hr _ _ hx he)
  simp [aboveAt,h,not_lt_of_ge hu.le]

theorem total_expansion {s : Finset ℝ} {q : ℝ → ℝ} (hq : ∀ t, q t < t)
    (hr : ∀ t, ∀ x ∈ s, q t < x → t ≤ x)
    (ha : ∀ i, Real.sqrt (squaredValues A i) ∈ s) (f : ℝ → ℝ) :
    singularTotal A f =
      ∑ t ∈ s, f t * (singularTotal A (aboveAt (q t)) - singularTotal A (aboveAt t)) := by
  unfold singularTotal
  simp only [← sum_sub_distrib,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => cut_expansion hq hr (ha i) f

end BoundaryDomains.Program
