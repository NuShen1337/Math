import Theoretical.Bounds.PortTests.ReadColumns
import Paper.Bounds.Weights.WeightedInstance

/-! # The soft degree is independent of the port width -/

noncomputable section
namespace BoundaryDomains.Bounds.Port

open Matrix Finset Worst Anchor Bridge Weighted
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {r m n k : ℕ} {G : Test V 2 21} {H : Test (V × Fin r) (2*r) (2*r-1+20)}
variable {x : V → Block ℝ n r} {g : V × Fin r → Space m} {Φ e a t : ℝ}
variable {B : Block ℝ k k} {d : ℝ} {w : Fin k → Fin k → ℕ}
  {T : Fin k → Finset (CopyIndex k × CopyIndex k)}

variable {F : Test (↥(labels w)) 2 21}

theorem soft_degree (hx : ∀ i, Expansion (copies w i) (T i) (1/10) 20)
    (hG : ∀ u v, v ∈ F.adj u ↔ v.val ∈ adjacent T u.val)
    (hf : ∀ u v, F.fixed u v = true ↔ matched u.val = matched v.val)
    (u : ↥(labels w)) : (Bridge.soft F u).card ≤ 20 := by
  have hs (v) (hv : v ∈ Bridge.soft F u) :
      v.val.1 = u.val.1 ∧ v.val.2 ∈ linked (T u.val.1) u.val.2 := by
    obtain ⟨ha,hb⟩ := soft_iff.mp hv
    apply (adjacent_iff.mp ((hG u v).mp ha)).2.resolve_left
    intro h
    have h' := (hf u v).mpr (by rw [h,same_mate])
    simp [h'] at hb
  refine le_trans ?_ (linked_degree (hx u.val.1) u.val.2)
  refine card_le_card_of_injOn (fun v => v.val.2) (fun v hv => (hs v hv).2) ?_
  intro v hv y hy he
  exact Subtype.ext (Sigma.ext ((hs v hv).1.trans (hs y hy).1.symm) (heq_of_eq he))

theorem matched_positive (hG : ∀ u v, v ∈ F.adj u ↔ v.val ∈ adjacent T u.val)
    (u v : ↥(labels w)) (hm : v ∈ F.adj u) (hn : u.val.1 ≠ v.val.1) :
    0 < w u.val.1 v.val.1 := by
  have h := (adjacent_iff.mp ((hG u v).mp hm)).2.resolve_right (fun he => hn he.1.symm)
  have hmem : u.val.2 ∈ Weighted.row w u.val.1 := (mem_sigma.mp u.property).2
  have hu : u.val.2 ∈ copies w u.val.1 := by
    unfold Weighted.row at hmem
    split at hmem
    · exact hmem
    · apply (hn _).elim
      rw [h]
      unfold mate
      simp only [mem_singleton] at hmem
      simp [hmem]
  have hl : u.val.2.2 < w u.val.1 u.val.2.1 := mem_range.mp (mem_sigma.mp hu).2
  rw [h]
  exact Nat.zero_lt_of_lt hl

end BoundaryDomains.Bounds.Port
