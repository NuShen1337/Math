import Theoretical.Bounds.Continuation.AdjacentSegments

/-! # Two-sided differentiability at every join, including the initial condition -/

noncomputable section
namespace BoundaryDomains.Bounds.Continuation

open Metric Filter Set
open scoped Topology Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {f : X → X} {K : Set X} {a b t h : ℝ} {x : X}

variable {β : ℕ → ℝ → X}

theorem walk_derivative (hh : 0 < h) (he : ∀ n, β n h = β (n+1) 0)
    (hd : ∀ n, ∀ s ∈ Icc 0 h, HasDerivAt (β n) (f (β n s)) s)
    (ht : 0 ≤ t) : HasDerivAt (walk h β) (f (walk h β t)) t := by
  rcases ht.eq_or_lt with h0|ht
  · subst t
    have ha := hd 0 0 ⟨le_rfl,hh.le⟩
    rw [walk_start hh β hh]
    exact ha.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hh)
      fun _ hu => walk_start hh β hu)
  have hr : HasDerivWithinAt (walk h β) (f (walk h β t)) (Ici t) t := by
    obtain ⟨hl,hr⟩ := right_index hh ht.le
    exact (segment_derivative hh he hd _ ⟨hl,hr.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hr) (Icc_subset_Icc hl le_rfl))
  have hl : HasDerivWithinAt (walk h β) (f (walk h β t)) (Iic t) t := by
    obtain ⟨n,hl,hr⟩ := left_index hh ht
    exact (segment_derivative hh he hd n ⟨hl.le,hr⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsLE hl) (Icc_subset_Icc le_rfl hr))
  have hu : Iic t ∪ Ici t = univ := Set.eq_univ_of_forall fun y => le_total y t
  exact (hl.union hr).hasDerivAt (by rw [hu];exact univ_mem)

end BoundaryDomains.Bounds.Continuation
