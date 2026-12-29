import Statement.Inverse.PlateauOrders.SlopeOrder
import Paper.Inverse.PlateauOrders.UndirectedPlateau
import Theoretical.Inverse.PlateauOrders.RetainedBlocks
import Paper.Inverse.PhaseBudget.MainBudgets

/-! # Near-maximizing tables with a logarithmic order bound -/

noncomputable section
namespace BoundaryDomains.Plateau

open Matrix Finset Filter Topology Real
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} {E : V → V → Prop} {i : Aggregation}
  {d n l : ℕ} {P : Table V d} {Q : Table V n} {x z q δ a b t : ℝ}

theorem first_orders_slope (hδ : 0 < δ) (hq : q < Fintype.card V)
    (hw : ∀ z, 0 < z → z ≤ δ → IsGreatest (spectrum .complex G.Adj z) q)
    (hD : Phase.FirstOrders G.Adj q δ) :
    SlopeOrders G q := by
  obtain ⟨R,hs,hu,hc⟩ := orientation_count G
  have hor : ∀ z, spectrum .complex R z = spectrum .complex G.Adj z :=
    orientation_spectrum hs _
  have he : envelope .complex R δ = q := by
    rw [envelope,hor]
    exact (hw δ hδ le_rfl).csSup_eq
  have hn := edge_exists hq he
  refine ⟨R,hs,hu,hc,fun j γ hγ => ?_⟩
  obtain ⟨hl,_,hb⟩ := slope_bounds hδ hq he j
  have ha := fee_pos hn j
  have hpos : 0 < slope j R q := lt_of_lt_of_le (div_pos (sub_pos.mpr hq) ha) hl
  have hlt : max 0 (slope j R q - γ) < slope j R q := max_lt hpos (sub_lt_self _ hγ)
  obtain ⟨_,⟨d,hd,P,hp,ht,rfl⟩,hr⟩ :=
    (lt_csSup_iff hb ⟨_,full_quotient hn hq j⟩).mp hlt
  have hs' : q < score P := by
    by_contra! hs'
    rw [max_eq_left (sub_nonpos.mpr hs'),zero_div] at hr
    exact (le_max_left _ _).not_gt hr
  rw [max_eq_right (sub_nonneg.mpr hs'.le)] at hr
  have hblocks := block_count ht ha (sub_pos.mpr hs') ((le_max_right _ _).trans_lt hr)
  obtain ⟨C,hC⟩ := (hD .complex).2.2.bound
  refine ⟨log (d:ℝ)+|C|+2,by have := log_natCast_nonneg d; positivity,?_⟩
  filter_upwards [hblocks,hC,Phase.small_windows hδ,
    Phase.time_tends.eventually (eventually_gt_atTop 1)] with x hx hCx hx' hxlog
  obtain ⟨l,hl₁,hl₂,hl₃⟩ := hx
  let n := Phase.leastOrder .complex G.Adj q x
  obtain ⟨hn',ho⟩ : 0 < n ∧ optimum .complex G.Adj n x = q :=
    ((hD .complex).1 x hx'.1 hx'.2).2.1
  obtain ⟨Q,hQ,hsQ⟩ := optimum_attained .complex G.Adj n hx'.1.le
  have hR : Fits .complex R x Q :=
    ⟨hQ.proj,hQ.coeff,fun u v huv => hQ.edge u v ((hs u v).mpr (.inl huv))⟩
  have hr' := (zero_le_one.trans (Phase.rate_at_least hxlog))
  change ‖log (n:ℝ)‖ ≤ C * ‖Phase.rate x‖ at hCx
  rw [Real.norm_eq_abs,abs_of_nonneg (log_natCast_nonneg _),Real.norm_eq_abs,
    abs_of_nonneg hr'] at hCx
  have hnlog := hCx.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hr')
  let t := 1/(1+(l:ℝ))
  have ht₀ : 0 ≤ t := by unfold t; positivity
  have ht₁ : t ≤ 1 := by
    rw [show t = 1/(1+(l:ℝ)) by rfl,div_le_iff₀ (by positivity : 0 < 1+(l:ℝ)),one_mul]
    exact le_add_of_nonneg_right (by positivity)
  have hfrac : t = ((1:ℕ):ℝ)/(((1:ℕ):ℝ)+(l:ℝ)) := by simp [t]
  refine ⟨_,mixture 1 l P Q,mixture_dimension hd hn' (by decide) l,
    block_log hd hn' hxlog hnlog hl₃,mixture_proj _ _ hp hQ.proj,?_,?_⟩
  · refine (mix_expense j R hd hn' (by decide) hfrac ht₀ ht₁ hp hQ.proj).trans
      ((add_le_add le_rfl ?_).trans hl₁)
    have he₁ := operator_bound j hn' hR
    exact (mul_le_mul_of_nonneg_left he₁ (sub_nonneg.mpr ht₁)).trans
      (mul_le_of_le_one_left (by positivity) (sub_le_self _ ht₀))
  · rw [mixture_score hd hn' (by decide) hfrac hp hQ.proj,hsQ,ho]
    change (slope j R q - γ)*x ≤ t*(score P-q) at hl₂
    constructor <;> linarith [value_bound hδ hq he j hx'.1.le]

end BoundaryDomains.Plateau
