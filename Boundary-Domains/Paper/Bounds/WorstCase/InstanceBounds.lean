import Theoretical.Bounds.WorstCase.TestCost
import Paper.Bounds.Frames.GroupBudget
import Paper.Bounds.Frames.PointFrames
import Paper.Bounds.Frames.TestDegree
import Paper.Bounds.Frames.ExactDistance
import Paper.Bounds.HardComponents.ExactWindows

/-! # Two estimates per instance, without changing the widths or the hard edges -/

noncomputable section
namespace BoundaryDomains.Bounds.Worst

open Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V W K : Type} [RCLike K] {n k p d m s Δ R : ℕ} {Φ ε : ℝ} {r : V → ℕ}

theorem finite_groups (A : Test V s Δ) :
    ∃ C : Finset V → Finset V, (∀ v, v ∈ C (A.group v)) ∧ (∀ w, (C w).card ≤ s) := by
  refine ⟨fun w => if w.card ≤ s then w else ∅,fun v => ?_,fun w => ?_⟩
  · simpa [A.size v] using A.member v
  · dsimp only
    split
    · assumption
    · simp

variable [Fintype V]

theorem gram_budget (A : Test V s Δ) {X : Frames K d r} (hx : Ortho X)
    (hr : ∀ v, r v ≤ R) (he : 0 < ε) :
    gramCost A X ε ≤ ⌈((s*R*(1+s*Δ) : ℕ) : ℝ)*(1+1/ε)⌉₊ := by
  obtain ⟨C,hc,hs⟩ := finite_groups A
  obtain ⟨T,ht,-,-⟩ := edge_list A
  obtain ⟨Y,hy,hh,hb⟩ := bounded_frames X hx hr A.group C A.adj T hc hs A.degree
    (fun e h => ⟨A.symmetric _ _ ((ht e).mp h),(ht e).mp h⟩) he
  refine GramFits.cost (Y := Y) ⟨hy,fun u v h => ⟨?_,hb (u,v) ((ht _).mpr h)⟩⟩
  exact fun hu => hh u v (A.hard u v h hu)

/-- A single configuration in the prescribed dimension realizes every
hard distance exactly and every other tested distance without contraction. -/
theorem metric_output (A : Test V s Δ) (X : V → Block ℝ d 1)
    (hx : ∀ u v, u ≠ v → dist (point (X u)) (point (X v)) ∈ Set.Icc (1:ℝ) Φ)
    (hp : 0 < Φ) (he : 0 < ε) :
    ∃ Y : V → Block ℝ (radialBudget s Δ Φ ε + (s*Δ+1)) 1,
      (∀ u v, A.hardGraph.Adj u v →
        dist (point (Y u)) (point (Y v)) = dist (point (X u)) (point (X v))) ∧
      ∀ u v, A.graph.Adj u v → ¬ A.hardGraph.Adj u v →
        dist (point (Y u)) (point (Y v)) ∈ Set.Icc (dist (point (X u)) (point (X v)))
          ((1+ε)*dist (point (X u)) (point (X v))) := by
  obtain ⟨C,hc,hs⟩ := finite_groups A
  obtain ⟨T,ht,-,-⟩ := edge_list A
  obtain ⟨Y,hh,hb⟩ := no_contraction X A.group C A.adj T hc hs A.degree
    (fun e h => ⟨A.symmetric _ _ ((ht e).mp h),(ht e).mp h⟩) hp he ((aspect_iff X hp.le).mpr hx)
  refine ⟨Y,(metric_window A X Y he.le).mp (fun u v h => ⟨?_,hb (u,v) ((ht _).mpr h)⟩)⟩
  exact fun hu => hh u v (A.hard u v h hu)

theorem metric_budget (A : Test V s Δ) {X : V → Block ℝ d 1} (hx : Aspect X Φ)
    (hp : 0 < Φ) (he : 0 < ε) :
    metricCost A X ε ≤ radialBudget s Δ Φ ε + (s*Δ+1) := by
  obtain ⟨Y,hY⟩ := metric_output A X ((aspect_iff X hp.le).mp hx) hp he
  exact MetricFits.cost ((metric_window A X Y he.le).mpr hY)

theorem real_exact (A : Test V s Δ) {X : Frames ℝ d r} (hx : Ortho X)
    (hr : ∀ v, r v ≤ R) (he : 0 ≤ ε) :
    (gramCost A X ε)^2 ≤ Fintype.card V * (2*Δ+2)*R^2 := by
  obtain ⟨T,ht,hT,-⟩ := edge_list A
  obtain ⟨m,Y,hy,hh,hm⟩ := Reduction.uniform_real X hx hr hT
  refine le_trans (Nat.pow_le_pow_left (GramFits.cost (Y := Y) ⟨hy,?_⟩) 2) hm
  intro u v h
  rw [hh (u,v) ((ht _).mpr h),sub_self,norm_zero]
  exact ⟨fun _ => rfl,he⟩

theorem complex_exact (A : Test V s Δ) {X : Frames ℂ d r} (hx : Ortho X)
    (hr : ∀ v, r v ≤ R) (he : 0 ≤ ε) :
    (gramCost A X ε)^2 ≤ Fintype.card V * (2*Δ+2)*R^2 := by
  obtain ⟨T,ht,hT,-⟩ := edge_list A
  obtain ⟨m,Y,hy,hh,hm⟩ := Reduction.uniform_complex X hx hr hT
  refine le_trans (Nat.pow_le_pow_left (GramFits.cost (Y := Y) ⟨hy,?_⟩) 2)
    (hm.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))))
  intro u v h
  rw [hh (u,v) ((ht _).mpr h),sub_self,norm_zero]
  exact ⟨fun _ => rfl,he⟩

theorem metric_exact (A : Test V s Δ) (X : V → Block ℝ d 1) (he : 0 ≤ ε) :
    (metricCost A X ε)^2 ≤ Fintype.card V * (2*Δ+2) := by
  obtain ⟨T,ht,-,hc⟩ := edge_list A
  obtain ⟨m,Y,hh,hm,-⟩ := Reduction.distances T X
  have h : MetricFits A X Y ε := by
    intro u v h
    have h' : energy (Y u - Y v) = energy (X u-X v) := hh (u,v) ((ht _).mpr h)
    rw [h']
    exact ⟨fun _ => rfl,le_rfl,le_mul_of_one_le_left (energy_nonneg _) (by nlinarith)⟩
  exact (Nat.pow_le_pow_left h.cost 2).trans (by nlinarith)

end BoundaryDomains.Bounds.Worst
