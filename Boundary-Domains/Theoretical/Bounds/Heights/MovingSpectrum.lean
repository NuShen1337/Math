import Theoretical.Bounds.Heights.KernelLimits

/-! # Uniform estimates over spectra of unbounded size -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Filter Real Topology
open scoped Classical

variable {x y s t : ℝ}
variable {S : Set Spectrum}

theorem bdd_mass (S : Set Spectrum) (t : ℝ) :
    BddAbove (mass t '' S) :=
  ⟨1,by rintro _ ⟨a,_,rfl⟩; exact (mass_range t a).2⟩

theorem bdd_potential (S : Set Spectrum) (hs : 0 < s) :
    BddAbove (potential s '' S) :=
  ⟨1,by rintro _ ⟨a,_,rfl⟩; exact (potential_range hs a).2⟩

theorem mass_mono (hS : S.Nonempty) :
    Monotone (fun t => upper (mass t) S) := by
  intro x y h
  apply csSup_le (hS.image _)
  rintro _ ⟨a,ha,rfl⟩
  refine le_trans (b := mass y a) ?_ (le_csSup (bdd_mass S y) ⟨a,ha,rfl⟩)
  apply div_le_div_of_nonneg_right _ (width_pos a).le
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h1 h2 <;> norm_num
  exact (h2 (h1.trans h)).elim

theorem threshold_limit (hS : S.Nonempty) :
    Tendsto (fun t => upper (mass t) S) (𝓝[>] 0)
      (𝓝 (sInf ((fun t => upper (mass t) S) '' Set.Ioi 0))) :=
  (mass_mono hS).tendsto_nhdsGT 0

theorem uniform (hS : S.Nonempty) (hs : 0 < s) (ht : 0 ≤ t) :
    upper (mass t) S + (kernel s t - 1) ≤ upper (potential s) S ∧
      upper (potential s) S ≤ upper (mass t) S + kernel s t := by
  constructor
  · rw [← le_sub_iff_add_le]
    apply csSup_le (hS.image _)
    rintro _ ⟨a,ha,rfl⟩
    rw [le_sub_iff_add_le]
    refine le_trans ?_ ((sandwich a hs ht).1.trans (le_csSup (bdd_potential S hs) ⟨a,ha,rfl⟩))
    nlinarith [(mass_range t a).2,(between hs ht).2]
  · apply csSup_le (hS.image _)
    rintro _ ⟨a,ha,rfl⟩
    exact (sandwich a hs ht).2.trans (add_le_add_left
      (le_csSup (bdd_mass S t) ⟨a,ha,rfl⟩) _)

/-- Supremum before the limit, for an arbitrary nonempty collection of spectra. -/
theorem moving (hS : S.Nonempty) :
    Tendsto (fun s => upper (potential s) S) (𝓝[>] 0)
      (𝓝 (sInf ((fun t => upper (mass t) S) '' Set.Ioi 0))) := by
  have hp : Tendsto (fun s : ℝ => s^2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using! right_zero.pow 2,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact pow_pos (show 0 < s from hs) 2
  have hr : Tendsto (fun s : ℝ => √s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using right_zero.sqrt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact sqrt_pos.mpr hs
  have hl := ((threshold_limit hS).comp hp).add (small_kernel.sub_const 1)
  have hu := ((threshold_limit hS).comp hr).add large_kernel
  rw [sub_self,add_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (uniform hS hs (sq_nonneg s)).1
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (uniform hS hs (sqrt_nonneg s)).2

end BoundaryDomains.Bounds.LogPotential
