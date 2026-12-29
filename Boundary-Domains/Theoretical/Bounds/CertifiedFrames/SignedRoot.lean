import Statement.Bounds.CertifiedFrames.SignedBrackets
import Theoretical.Inverse.AlgebraicInput.RationalEvaluation
import Theoretical.Inverse.Shared.RootSlope

/-! # Every real algebraic coordinate admits a rational sign code -/

noncomputable section
namespace BoundaryDomains.Bounds.FrameCode

open Isolator Polynomial Filter Topology

variable {A : Data} {x : ℝ}

theorem oriented_code (ha : IsAlgebraic ℚ x) : ∃ A, Oriented A x := by
  obtain ⟨g,hg,hd⟩ := Program.oriented_polynomial ha
  have hf : HasDerivAt (fun y : ℝ => aeval y g) (aeval x (derivative g)) x :=
    g.hasDerivAt_aeval x
  have hn : ∀ᶠ y : ℝ in 𝓝[≠] x, aeval y g ≠ 0 := by
    filter_upwards [hf.tendsto_slope.eventually (lt_mem_nhds hd)] with y hy
    intro hz
    change 0 < slope (fun z : ℝ => aeval z g) x y at hy
    rw [slope_def_field,hz,hg,sub_zero,zero_div] at hy
    exact (lt_irrefl _ hy)
  rw [eventually_nhdsWithin_iff] at hn
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    (hn.and (Program.signed_neighborhood g hg hd))
  obtain ⟨l,hl,hx⟩ := exists_rat_btwn (show x-δ < x by linarith)
  obtain ⟨r,hy,hr⟩ := exists_rat_btwn (show x < x+δ by linarith)
  obtain ⟨f,hf⟩ := coefs_cover g
  have hnear (y : ℝ) (hl' : (l:ℝ) ≤ y) (hr' : y ≤ (r:ℝ)) : dist y x < δ := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  refine ⟨⟨f,l,r⟩,⟨⟨⟨hx.le,hy.le⟩,?_,?_⟩,?_⟩⟩
  · change aeval x (poly f) = 0
    rwa [hf]
  · intro y hl' hr' hz
    change aeval y (poly f) = 0 at hz
    rw [hf] at hz
    by_contra hne
    exact (h (hnear y hl' hr')).1 hne hz
  intro q hl' hr'
  have hv := (h (hnear q (Rat.cast_le.mpr hl') (Rat.cast_le.mpr hr'))).2.2
  change atRat f q < 0 ↔ _
  rw [← Rat.cast_lt (K := ℝ),Rat.cast_zero,cast_at,hf]
  exact ⟨fun hs => lt_of_not_ge (fun hu => hs.not_ge (hv.2 hu)),hv.1⟩

end BoundaryDomains.Bounds.FrameCode
