import Theoretical.Bounds.Heights.LogPrice

/-! # The penalized optimum and a necessary cost for a moving optimizer -/

noncomputable section
namespace BoundaryDomains.Bounds.LogPotential

open Filter Real Topology
open scoped Classical

variable {x y s t : ℝ}

variable {J : Type*} {a : J → Spectrum} {W : J → ℝ}

theorem demand : Tendsto (fun s : ℝ => log (1/s)) (𝓝[>] 0) atTop := by
  simpa only [one_div,log_inv,Function.comp_def] using! tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero

theorem fixed_price (a : Spectrum) (W : ℝ) :
    Tendsto (fun s => potential s a - cost s W a) (𝓝[>] 0) (𝓝 (mass 0 a)) := by
  have ht := (tendsto_const_nhds (x := W/(a.size:ℝ))).div_atTop demand
  have hu := (fixed a).sub ht
  rw [sub_zero] at hu
  refine hu.congr fun s => ?_
  change potential s a - W / a.size / log (1/s) = _
  unfold cost
  ring

theorem priced_bounds
    (hw : ∀ j, -log (pseudoDet (a j)) ≤ W j) (hs : 0 < s) (hs' : s < 1) :
    ∀ j, potential s (a j) - cost s (W j) (a j) ≤
      upper (mass 0) (Set.range a) + ((1+1/log 2)/exp 1) / log (1/s) :=
  fun j => (priced (a j) hs hs' (hw j)).trans (add_le_add_left
    (le_csSup (bdd_mass (Set.range a) 0) ⟨a j,⟨j,rfl⟩,rfl⟩) _)

/-- The index distinguishes matrices with the same spectrum and different entry fields. -/
theorem penalized [Nonempty J] (hw : ∀ j, -log (pseudoDet (a j)) ≤ W j) :
    Tendsto (fun s => ⨆ j, potential s (a j) - cost s (W j) (a j))
      (𝓝[>] 0) (𝓝 (upper (mass 0) (Set.range a))) := by
  have hh := (tendsto_const_nhds (x := (1+1/log 2)/exp 1)).div_atTop demand
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  refine tendsto_order.mpr ⟨fun x hx => ?_,fun x hx => ?_⟩
  · obtain ⟨_,⟨_,⟨j,rfl⟩,rfl⟩,hj⟩ := exists_lt_of_lt_csSup
      ((Set.range_nonempty a).image _) hx
    filter_upwards [he,(fixed_price (a j) (W j)).eventually (lt_mem_nhds hj)] with s hs hj
    exact lt_of_lt_of_le hj (le_ciSup (show BddAbove (Set.range
      fun j => potential s (a j) - cost s (W j) (a j)) from
      ⟨_,Set.forall_mem_range.mpr (priced_bounds hw hs.1 hs.2)⟩) j)
  · have hu := hh.const_add (upper (mass 0) (Set.range a))
    rw [add_zero] at hu
    filter_upwards [he,hu.eventually (gt_mem_nhds hx)] with s hs ht
    exact lt_of_le_of_lt (ciSup_le (priced_bounds hw hs.1 hs.2)) ht

/-- A lower limit, stated by eventual strict inequalities so it also covers divergence to infinity. -/
theorem price_floor (hw : ∀ j, -log (pseudoDet (a j)) ≤ W j)
    {g : ℝ → J} (hg : Tendsto (fun s => potential s (a (g s))) (𝓝[>] 0) (𝓝 t))
    (hx : x < t - upper (mass 0) (Set.range a)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), x < cost s (W (g s)) (a (g s)) := by
  have hh := (tendsto_const_nhds (x := (1+1/log 2)/exp 1)).div_atTop demand
  have hu := hg.sub (hh.const_add (upper (mass 0) (Set.range a)))
  rw [add_zero] at hu
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,hu.eventually (lt_mem_nhds hx)] with s hs ht
  change x < potential s (a (g s)) - (upper (mass 0) (Set.range a) +
    ((1+1/log 2)/exp 1) / log (1/s)) at ht
  linarith [priced_bounds hw hs.1 hs.2 (g s)]

end BoundaryDomains.Bounds.LogPotential
