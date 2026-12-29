import Statement.Bounds.Continuation.StepData

/-! # Right and left time segments at an arbitrary observation time -/

noncomputable section
namespace BoundaryDomains.Bounds.Continuation

open Metric Filter Set
open scoped Topology Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {f : X → X} {K : Set X} {a b t h : ℝ} {x : X}

theorem right_index (hh : 0 < h) (ht : 0 ≤ t) :
    (index h t:ℝ)*h ≤ t ∧ t < ((index h t:ℝ)+1)*h := by
  exact ⟨(le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht hh.le)),
    (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)⟩

theorem left_index (hh : 0 < h) (ht : 0 < t) :
    ∃ n : ℕ, (n:ℝ)*h < t ∧ t ≤ ((n:ℝ)+1)*h := by
  obtain ⟨hl,hr⟩ := right_index hh ht.le
  rcases hl.eq_or_lt with he|hl
  · cases hn : index h t with
    | zero => simp [hn] at he;linarith
    | succ n =>
      refine ⟨n,?_,?_⟩ <;> rw [hn,Nat.cast_succ] at he <;> nlinarith
  exact ⟨_,hl,hr.le⟩

theorem index_on (hh : 0 < h) {n : ℕ} (hl : (n:ℝ)*h ≤ t) (hr : t < ((n:ℝ)+1)*h) :
    index h t = n := by
  have he := (le_div_iff₀ hh).mpr hl
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans he)).mpr ⟨he,(div_lt_iff₀ hh).mpr hr⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem walk_start (hh : 0 < h) (β : ℕ → ℝ → X) (ht : t < h) :
    walk h β t = β 0 t := by
  have he : index h t = 0 := Nat.floor_eq_zero.mpr ((div_lt_one hh).mpr ht)
  simp [walk,he]

end BoundaryDomains.Bounds.Continuation
