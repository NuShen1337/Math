import Statement.Bounds.Frames.ClosedTests

/-! # Minimal neighborhood loads and monotonicity of the radial estimate -/

noncomputable section
namespace BoundaryDomains.Bounds

open Finset Filter Topology
open scoped Classical ComplexOrder

variable {V : Type*} [Fintype V] {S : V → Finset V} {T : Finset (V × V)}

theorem covers_iff_closedTests :
    Covers S T ↔ ∀ v, closedTests T v ⊆ S v := by
  constructor
  · rintro ⟨hs,ht⟩ v w hw
    rcases (mem_filter.mp hw).2 with rfl|h|h
    · exact hs _
    · exact (ht (v,w) h).2
    · exact (ht (w,v) h).1
  · intro h
    exact ⟨fun v => h v (by simp [closedTests]),
      fun e he => ⟨h e.2 (by simp [closedTests,he]),h e.1 (by simp [closedTests,he])⟩⟩

theorem least_load (r : V → ℕ) (hc : Covers S T) (v : V) :
    load r (closedTests T) v ≤ load r S v := by
  exact sum_le_sum_of_subset_of_nonneg (covers_iff_closedTests.mp hc v) (by intros; omega)

theorem least_estimate (r : V → ℕ) (hc : Covers S T) {m : ℕ}
    (hm : ∀ v, load r S v < m) (u v : V) :
    radialFloor m (load r S u) (load r S v) ≤
      radialFloor m (load r (closedTests T) u) (load r (closedTests T) v) := by
  have hu : (load r (closedTests T) u:ℝ) ≤ load r S u := by exact_mod_cast least_load r hc u
  have hv : (load r (closedTests T) v:ℝ) ≤ load r S v := by exact_mod_cast least_load r hc v
  have hp : 0 < (m:ℝ) - min (load r S u:ℝ) (load r S v) :=
    sub_pos.mpr ((min_le_left _ _).trans_lt (by exact_mod_cast hm u))
  unfold radialFloor
  exact max_le_max le_rfl (sub_le_sub_left
    (div_le_div₀ (by positivity) (max_le_max hu hv) hp
      (sub_le_sub_left (min_le_min hu hv) _)) _)

theorem empty_load (r : V → ℕ) [IsEmpty V] :
    univ.sup (load r (closedTests T)) = 0 := by
  simp

end BoundaryDomains.Bounds
