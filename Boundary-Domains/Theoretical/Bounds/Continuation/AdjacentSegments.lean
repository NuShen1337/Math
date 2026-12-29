import Theoretical.Bounds.Continuation.SegmentBounds

/-! # Agreement at joining times and derivatives along single closed segments -/

noncomputable section
namespace BoundaryDomains.Bounds.Continuation

open Metric Filter Set
open scoped Topology Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {f : X → X} {K : Set X} {a b t h : ℝ} {x : X}

variable {β : ℕ → ℝ → X}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem walk_segment (hh : 0 < h) (he : ∀ n, β n h = β (n+1) 0)
    (n : ℕ) (ht : t ∈ Icc ((n:ℝ)*h) (((n:ℝ)+1)*h)) :
    walk h β t = β n (t-n*h) := by
  unfold walk
  rcases ht.2.eq_or_lt with hte|hlt
  · have h₀ : t = ((n+1:ℕ):ℝ)*h := by rw [Nat.cast_succ];exact hte
    have hi := index_on hh h₀.ge (by linarith)
    rw [hi,← h₀,sub_self,← he,hte,show ((n:ℝ)+1)*h-n*h=h by ring]
  rw [index_on hh ht.1 hlt]

theorem segment_derivative (hh : 0 < h) (he : ∀ n, β n h = β (n+1) 0)
    (hd : ∀ n, ∀ s ∈ Icc 0 h, HasDerivAt (β n) (f (β n s)) s)
    (n : ℕ) (ht : t ∈ Icc ((n:ℝ)*h) (((n:ℝ)+1)*h)) :
    HasDerivWithinAt (walk h β) (f (walk h β t)) (Icc ((n:ℝ)*h) (((n:ℝ)+1)*h)) t := by
  have h0 : t-n*h ∈ Icc (0:ℝ) h := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have ha : HasDerivAt (fun s : ℝ => s - n*h) 1 t := (hasDerivAt_id' t).sub_const _
  have hb := (hd n _ h0).scomp t ha
  rw [one_smul,← walk_segment hh he n ht] at hb
  exact hb.hasDerivWithinAt.congr (fun _ hm => walk_segment hh he n hm) (walk_segment hh he n ht)

end BoundaryDomains.Bounds.Continuation
