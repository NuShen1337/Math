import Statement.Inverse.Cubic.ThreadGraph
import Theoretical.Foundations.Tables.Optimality

/-! # Composition of two conversions and the exact fixed-order value -/

noncomputable section
namespace BoundaryDomains.Cubic

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical

variable {V W : Type} {G H : SimpleGraph V} {r k n d : ℕ} {x y a b u v : V}

variable {U : Type} [Fintype V] [Fintype W] [Fintype U] {J : SimpleGraph W}
  {K : SimpleGraph U} {B C s t : ℝ}

theorem compose_window (h : WindowTransfer G J (k:ℝ) B s)
    (g : WindowTransfer J K (n:ℝ) C t) :
    WindowTransfer G K (↑(k+n:ℕ)) (B*C) (min (min s (s/C)) t) := by
  have hc := g.factor
  refine ⟨mul_pos h.factor hc,lt_min (lt_min h.radius (div_pos h.radius hc)) g.radius,?_,?_⟩
  · intro F d z a hz hw ha
    rw [Nat.cast_add,← add_assoc]
    exact g.build hz (le_min_iff.mp hw).2
      (h.build hz (le_min_iff.mp (le_min_iff.mp hw).1).1 ha)
  intro F d z a hz hw ha
  rw [Nat.cast_add,← add_assoc] at ha
  have he : C*z ≤ s := by
    rw [mul_comm]
    exact (le_div_iff₀ hc).mp (le_min_iff.mp (le_min_iff.mp hw).1).2
  rw [mul_assoc]
  exact h.read (mul_nonneg hc.le hz) he (g.read hz (le_min_iff.mp hw).2 ha)

theorem window_value (h : WindowTransfer G J (k:ℝ) B s) (F : Coeff) (hd : 0 < d) :
    optimum F J.Adj d 0 = optimum F G.Adj d 0 + k := by
  apply le_antisymm
  · apply sub_le_iff_le_add.mp
    apply (reaches_iff hd le_rfl).mp
    have hh := h.read (F:=F) (d:=d) (τ:=optimum F J.Adj d 0-k) le_rfl h.radius.le
      ((reaches_iff hd le_rfl).mpr (by simp))
    rwa [mul_zero] at hh
  exact (reaches_iff hd le_rfl).mp
    (h.build le_rfl h.radius.le ((reaches_iff hd le_rfl).mpr le_rfl))

end BoundaryDomains.Cubic
