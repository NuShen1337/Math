import Paper.Inverse.EffectiveCubic.CubicAlgorithm

/-! # Size, score shift and both tolerance constants for the same numbered cubic graph -/

noncomputable section
namespace BoundaryDomains.CodeGraph

open Finset Filter Topology
open scoped Classical ComplexOrder

open Cubic SimpleGraph

theorem path_window (D : Diagram) (r : ℕ) :
    let n := span (Hub D) r
    WindowTransfer D.G (D.paths r).G (D.pathCost r) (penalty n)
      (min (min (1/2) ((1/2)/penalty n)) (width n)) := by
  let slot := pathSlot (hubNumber D) r
  let e : (D.paths r).G ≃g thread (fan D.G) slot :=
    graphIso (hubGraph D r) (pathNumber D r)
  have h := iso_window e (compose_window (fan_transfer D.G) (thread_transfer (fan D.G) slot))
  rw [one_mul] at h
  exact h

theorem Diagram.cubic_parameters (D : Diagram) {r : ℕ} (hr : 3 ≤ r) :
    let m := Fintype.card (Hub D)
    let n := r*m
    let k := 2*4^(r+1)+r+2
    let h := Fintype.card (Spare (D.paths r))
    let B := 1+24*(n:ℝ)
    let ρ := min (min (1/(2*B)) (1/(4+24*(n:ℝ)))) (BoundaryDomains.Cycle.jump k/2)
    (D.cubic r).1.n = m*(2*n+1)+h*(2*k+1) ∧
    (D.cubic r).2 = 1 + m*n + h*k ∧
    WindowTransfer D.G (D.cubic r).1.G (D.cubic r).2 B ρ := by
  intro m n k h B ρ
  rw [Diagram.cubic,max_eq_left hr]
  constructor
  · change m*(n+1+n) + h*(k+1+k) = _
    ring
  refine ⟨rfl,?_⟩
  have hn : 0 < portSize r := by unfold portSize; omega
  have ht := compose_window (path_window D r)
    (seal_window (D.paths r) (fullPairs r) hn (BoundaryDomains.Cycle.jump_positive _))
  rw [mul_one,div_one,min_self] at ht
  have hw : min (1/2) ((1/2)/penalty n) = 1/(2*penalty n) := by
    have hb : 1 ≤ penalty n := by unfold penalty; simp
    rw [min_eq_right (div_le_self (by norm_num) hb),div_div]
  change WindowTransfer _ _ _ _ (min (min (min (1/2) ((1/2)/penalty n)) (width n)) _) at ht
  rw [hw] at ht
  exact ht

end BoundaryDomains.CodeGraph
