import Paper.Bounds.FlowLimits.Paths

/-! # Uniform convergence over all strict starts of bounded order -/

noncomputable section
namespace BoundaryDomains.Bounds.Flow

open Matrix Finset Factor
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

variable {V : Type} {E : V → V → Prop} {F : Coeff}
variable {d k n m Δ : ℕ} {x z : ℝ} {P : Table V d} {r : V → ℕ}
variable {A : Block ℂ d k} {B : Block ℂ d m} {C : Block ℂ n k} {D : Block ℂ n m}

variable [Fintype V] {Q : ℝ → Table V d} {X Y : ℝ → Square d} {t T : ℝ}
variable {B : Block ℂ d k} {J R M N : Square d}

open Filter Topology
variable [Nonempty V]

theorem restricted_lower (hL : ∀ v, ¬E v v) (hn : 0 < n) (ht : 0 ≤ T) :
    capped .complex E n 0 ≤ restricted E n T := by
  apply capped_le hn
  intro d hd hb
  obtain ⟨v,hv,he⟩ := optimal_run hL hd
  exact (he T ht).trans (v.le_restricted ht (hv.trans_le hb))

theorem restricted_upper (hL : ∀ v, ¬E v v) (hn : 0 < n) (ht : 0 < T) (hz : 0 < z) :
    restricted E n T ≤ capped .complex E n z + Real.log (1+1/z)/T := by
  obtain ⟨v,hv,_⟩ := optimal_run hL hn
  refine csSup_le ⟨_,v,hv.le,rfl⟩ ?_
  rintro _ ⟨u,hu,rfl⟩
  exact u.upper hu hz ht

theorem restricted_limit (hL : ∀ v, ¬E v v) (hn : 0 < n) :
    Tendsto (restricted E n) atTop (𝓝 (capped .complex E n 0)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact hb.trans_le (restricted_lower hL hn ht)
  intro b hb
  obtain ⟨a,ha,hab⟩ := exists_between hb
  obtain ⟨z,hz,he⟩ := bounded_window E n (sub_pos.mpr ha)
  have hs : capped .complex E n z ≤ a := by
    refine capped_le hn fun d hd hb => ?_
    have h := he z hz.le le_rfl d hd hb
    linarith [optimum_le_capped .complex E (le_refl 0) hd hb]
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (remainder_tendsto (capped .complex E n z) z).eventually (gt_mem_nhds (hs.trans_lt hab))]
    with t ht huh
  exact (restricted_upper hL hn ht hz).trans_lt huh

theorem Run.limit_bounded (hL : ∀ v, ¬E v v) (v : Run E) {a : ℝ}
    (h : Tendsto v.reading atTop (𝓝 a)) : a ≤ capped .complex E v.order 0 := by
  refine le_of_tendsto_of_tendsto h (restricted_limit hL v.order_pos) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact v.le_restricted ht le_rfl

end BoundaryDomains.Bounds.Flow
