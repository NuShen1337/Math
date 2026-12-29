import Theoretical.Inverse.Allocation.SupplyFlow

/-! # An integral joint allocation for arbitrary finite rows and columns -/

noncomputable section
namespace BoundaryDomains.Minimum

open Matrix Finset Filter Topology Program
open scoped Classical Matrix Matrix.Norms.L2Operator ComplexOrder

variable {V W I J K : Type} {d m n k : ℕ} {x y z s t : ℝ}
  {G : V → V → Prop} {H : W → W → Prop}

theorem allocate [Fintype V] [Fintype W] (f : V → ℕ) (g : W → ℕ)
    (hf : n ≤ ∑ v, f v) (hg : n ≤ ∑ w, g w) :
    ∃ M : V → W → ℕ, (∀ v, ∑ w, M v w ≤ f v) ∧ (∀ w, ∑ v, M v w ≤ g w) ∧
      ∑ v, ∑ w, M v w = n := by
  induction n generalizing f g with
  | zero => exact ⟨fun _ _ => 0,by simp⟩
  | succ n ih =>
    obtain ⟨a,f',hf',ha⟩ := capacity_step f hf
    obtain ⟨b,g',hg',hb⟩ := capacity_step g hg
    obtain ⟨M,hv,hw,he⟩ := ih f' g' hf' hg'
    let L (v : V) (w : W) := M v w + if v=a ∧ w=b then 1 else 0
    have hr (v : V) : ∑ w, L v w = (∑ w, M v w) + if v=a then 1 else 0 := by
      by_cases h : v=a <;> simp [L,Finset.sum_add_distrib,h]
    have hc (w : W) : ∑ v, L v w = (∑ v, M v w) + if w=b then 1 else 0 := by
      by_cases h : w=b <;> simp [L,Finset.sum_add_distrib,h]
    refine ⟨L,fun v => ?_,fun w => ?_,?_⟩
    · rw [hr,ha]
      exact Nat.add_le_add_right (hv v) _
    · rw [hc,hb]
      exact Nat.add_le_add_right (hw w) _
    · simp_rw [hr]
      simp [Finset.sum_add_distrib,he]

end BoundaryDomains.Minimum
