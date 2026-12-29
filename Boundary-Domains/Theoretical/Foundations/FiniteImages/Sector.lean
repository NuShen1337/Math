import Statement.Foundations.Groups.SectorData

/-! # The central character on left cosets, including the multiplication law -/

noncomputable section
namespace BoundaryDomains.RootTable

open Matrix Finset

variable {G : Type} [Group G] (w : G)

theorem winding_spec (g : G) (i : OrbitSpace w) :
    w ^ winding w g i = (g • i).out⁻¹ * (g * i.out) := by
  unfold winding
  exact Classical.choose_spec (p:=fun k : ℤ => w ^ k = (g • i).out⁻¹ * (g * i.out)) _

theorem central_acts (hw : w ∈ Subgroup.center G) (i : OrbitSpace w) : w • i = i := by
  have h : (QuotientGroup.mk (w*i.out) : OrbitSpace w) = i := by
    rw [← Subgroup.mem_center_iff.mp hw i.out,QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_zpowers w)]
    exact QuotientGroup.out_eq' i
  change w • (QuotientGroup.mk i.out : OrbitSpace w) = i at h
  rwa [QuotientGroup.out_eq'] at h

variable (ξ : unitary ℂ) (hξ : ξ ^ orderOf w = 1)

include hξ in
theorem compatible_phase {a b : ℤ} (h : w^a = w^b) : ξ^a = ξ^b := by
  apply orderOf_dvd_sub_iff_zpow_eq_zpow.mp
  apply dvd_trans _ (orderOf_dvd_sub_iff_zpow_eq_zpow.mpr h)
  exact_mod_cast orderOf_dvd_iff_pow_eq_one.mpr hξ

include hξ in
theorem cycle_mul (g h : G) (i : OrbitSpace w) :
    cyclePhase w ξ (g*h) i = cyclePhase w ξ g (h • i) * cyclePhase w ξ h i := by
  unfold cyclePhase
  rw [← _root_.zpow_add]
  apply compatible_phase _ _ hξ
  rw [_root_.zpow_add,winding_spec,winding_spec,winding_spec,mul_smul]
  simp only [mul_assoc,mul_inv_cancel_left]

include hξ in
theorem cycle_one (i : OrbitSpace w) : cyclePhase w ξ 1 i = 1 := by
  have h := cycle_mul w ξ hξ 1 1 i
  rw [one_mul,one_smul] at h
  exact (mul_eq_left.mp h.symm)

include hξ in
theorem cycle_central (hw : w ∈ Subgroup.center G) (i : OrbitSpace w) :
    cyclePhase w ξ w i = ξ := by
  unfold cyclePhase
  refine (compatible_phase w ξ hξ (b:=1) ?_).trans (zpow_one _)
  rw [winding_spec,central_acts w hw,← Subgroup.mem_center_iff.mp hw i.out,
    inv_mul_cancel_left,zpow_one]

variable [DecidableEq (OrbitSpace w)]

include hξ in
theorem sector_one : sector w ξ 1 = 1 := by
  ext i j
  simp [sector,cycle_one w ξ hξ,Matrix.one_apply]

include hξ in
theorem sector_central (hw : w ∈ Subgroup.center G) :
    sector w ξ w = ξ.val • (1 : Matrix (OrbitSpace w) (OrbitSpace w) ℂ) := by
  ext i j
  simp [sector,cycle_central w ξ hξ hw,central_acts w hw,Matrix.one_apply,mul_ite]

variable [Fintype (OrbitSpace w)]

include hξ in
theorem sector_mul (g h : G) : sector w ξ (g*h) = sector w ξ g * sector w ξ h := by
  ext i j
  simp only [Matrix.mul_apply,sector,of_apply,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,mul_smul,ite_mul,zero_mul,cycle_mul w ξ hξ]
  rfl

theorem sector_unitary (g : G) : sector w ξ g ∈ unitary (Matrix (OrbitSpace w) (OrbitSpace w) ℂ) := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (sector w ξ g)ᴴ * sector w ξ g = 1
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,sector,of_apply,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Matrix.one_apply]
  by_cases h : i=j
  · subst j
    simpa using Unitary.star_mul_self_of_mem (cyclePhase w ξ g i).property
  have hn : g • j ≠ g • i := fun hd => h (MulAction.injective g hd).symm
  simp [hn,h]

end BoundaryDomains.RootTable
