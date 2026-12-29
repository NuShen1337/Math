import Theoretical.Inverse.AlgebraicInput.Brackets
import Theoretical.Inverse.Shared.RootSlope

/-! # A rational polynomial and a strict isolating interval for each real algebraic input -/

noncomputable section
namespace BoundaryDomains.Isolator

open Filter Topology Polynomial

variable {x : ℝ}

theorem interior_of_algebraic (ha : IsAlgebraic ℚ x) : ∃ A, Interior A x := by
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
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp hn
  obtain ⟨l,hl,hx⟩ := exists_rat_btwn (show x-δ < x by linarith)
  obtain ⟨r,hy,hr⟩ := exists_rat_btwn (show x < x+δ by linarith)
  obtain ⟨f,hf⟩ := coefs_cover g
  refine ⟨⟨f,l,r⟩,⟨⟨⟨hx.le,hy.le⟩,?_,?_⟩,hx,hy⟩⟩
  · change aeval x (poly f) = 0
    rwa [hf]
  · intro y hl' hr' hz
    change (l:ℝ) ≤ y at hl'
    change y ≤ (r:ℝ) at hr'
    change aeval y (poly f) = 0 at hz
    rw [hf] at hz
    by_contra hne
    exact h (show dist y x < δ by rw [Real.dist_eq,abs_lt]; constructor <;> linarith) hne hz

theorem algebraic_iff_defines : IsAlgebraic ℚ x ↔ ∃ A, Defines A x := by
  constructor
  · intro hx
    obtain ⟨A,ha⟩ := interior_of_algebraic hx
    exact ⟨A,ha.toDefines⟩
  · rintro ⟨A,ha⟩
    exact represented_algebraic (bracket_interior ha)

end BoundaryDomains.Isolator
