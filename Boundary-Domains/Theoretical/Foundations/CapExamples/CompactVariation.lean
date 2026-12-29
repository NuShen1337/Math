import Theoretical.Foundations.Tables.FamilyLimits
import Mathlib.Topology.Semicontinuity.Basic

/-! # A zero-error witness under semicontinuity and a compact cost cap -/

noncomputable section
namespace BoundaryDomains.Family

open Filter Topology

variable (A : Family) {X : Type*} (R : Measurements X)

theorem compact_variation [TopologicalSpace X] (d : ℕ)
    (hc : IsCompact {x | R.cost x ≤ d+1}) (he : LowerSemicontinuous R.error)
    (hs : UpperSemicontinuous R.score)
    (hv : ∀ z, 0 ≤ z → IsLUB {r | ∃ x, R.cost x ≤ d+1 ∧ R.error x ≤ z ∧ R.score x = r}
      (A.f d z)) :
    A.base d = A.localLimit d ∧
      ∃ x, R.cost x ≤ d+1 ∧ R.error x ≤ 0 ∧ R.score x = A.localLimit d := by
  let S := fun z : PositiveWindow =>
    {x | R.error x ≤ z.val} ∩ {x | A.localLimit d-z.val ≤ R.score x}
  have hs' (z : PositiveWindow) : IsClosed (S z) :=
    (he.isClosed_preimage _).inter (hs.isClosed_preimage _)
  have hd : Directed (· ⊇ ·) S := by
    intro z w
    refine ⟨min z w,?_,?_⟩
    · have h : (min z w).val ≤ z.val := min_le_left z w
      exact fun x hx => ⟨hx.1.trans h,(sub_le_sub_left h _).trans hx.2⟩
    · have h : (min z w).val ≤ w.val := min_le_right z w
      exact fun x hx => ⟨hx.1.trans h,(sub_le_sub_left h _).trans hx.2⟩
  have h : ¬ Disjoint {x | R.cost x ≤ d+1} (⋂ z, S z) := by
    intro hh
    obtain ⟨z,hz⟩ := hc.elim_directed_family_closed S hs' hh hd
    have hz' : 0 < z.val := z.property
    obtain ⟨_,⟨x,hx,hy,rfl⟩,hr,_⟩ := (hv _ hz'.le).exists_between
      ((sub_lt_self _ hz').trans_le (A.local_le d hz'))
    exact Set.disjoint_left.mp hz hx ⟨hy,hr.le⟩
  obtain ⟨x,hx,hy⟩ := Set.not_disjoint_iff.mp h
  have hall := Set.mem_iInter.mp hy
  have hzero : R.error x ≤ 0 := by
    by_contra! ht
    exact (half_lt_self ht).not_ge (hall ⟨R.error x/2,half_pos ht⟩).1
  have hl : A.localLimit d ≤ R.score x := by
    by_contra! ht
    have ht' := (hall ⟨(A.localLimit d-R.score x)/2,half_pos (sub_pos.mpr ht)⟩).2
    change A.localLimit d - (A.localLimit d-R.score x)/2 ≤ R.score x at ht'
    linarith
  have hu : R.score x ≤ A.base d := (hv _ le_rfl).1 ⟨x,hx,hzero,rfl⟩
  exact ⟨(A.base_le_local d).antisymm (hl.trans hu),x,hx,hzero,
    (hu.trans (A.base_le_local d)).antisymm hl⟩

end BoundaryDomains.Family
