import Paper.Foundations.Resources.FamilyEscape

/-! # Escape is divergence of the least cost of actual realizations -/

noncomputable section
namespace BoundaryDomains.OrderAudit

open Matrix Filter Topology Finset
open scoped Classical Matrix Matrix.Norms.L2Operator ENat

variable {V : Type*} {E : V → V → Prop} {d b c : ℕ}
variable {z ε t : ℝ} {P Q : Square d} {F : Coeff}

theorem escape_iff_divergence {X : Type*} (R : Measurements X) (t : ℝ) :
    t ∈ R.escape ↔
      (∀ z : ℝ, 0 < z → ∃ x, R.error x ≤ z ∧ t ≤ R.score x) ∧
      Tendsto (fun z => sInf {d : ℕ | ∃ x, R.cost x = d ∧ R.error x ≤ z ∧ t ≤ R.score x})
        (𝓝[>] 0) atTop := by
  let S (z : ℝ) := {d : ℕ | ∃ x, R.cost x = d ∧ R.error x ≤ z ∧ t ≤ R.score x}
  refine and_congr_right fun feas => ?_
  constructor
  · intro esc
    apply tendsto_atTop.2
    intro b
    obtain ⟨w,hw,hw'⟩ := esc b
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hw)]
      with z hz hzw
    obtain ⟨x,hx,ht⟩ := feas z hz
    have he : (S z).Nonempty := ⟨R.cost x,x,rfl,hx,ht⟩
    obtain ⟨y,hy,h₁,h₂⟩ := Nat.sInf_mem he
    change b ≤ sInf (S z)
    by_contra! h
    exact (hw' y (by omega) (h₁.trans (le_of_lt hzw))).not_ge h₂
  · intro h d
    obtain ⟨z,hz,hw⟩ := ((eventually_mem_nhdsWithin).and
      ((tendsto_atTop.1 h) (d+2))).exists
    refine ⟨z,hz,fun x hx he => ?_⟩
    by_contra! hs
    have h' := Nat.sInf_le (show R.cost x ∈ S z from ⟨x,rfl,he,hs⟩)
    change d+2 ≤ sInf (S z) at hw
    omega

end BoundaryDomains.OrderAudit
