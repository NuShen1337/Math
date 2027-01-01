import Paper.EdgeCount
import Paper.PackingToRank

/-! # The Boundary Domains certificate

The complex proof uses the zero-tolerance peak ranks of the smaller graph.
The exact budget and the gap then follow from the packing transfer.
-/

noncomputable section
namespace TreeRank.Binary
open PackingToRank BoundaryDomains Matrix Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

set_option synthInstance.maxSize 2048

theorem bd_table (k : ℕ) : ∃ P : Table Vtx (order k), Fits .complex board.graph.Adj 0 P ∧
    totalRank P + 8 = 1118 * order k := by
  obtain ⟨A,hA,ht⟩ := packing ℂ k
  rw [group_count, card_ambient] at ht
  let e := Fintype.equivFinOfCardEq (card_ambient k)
  let f := Matrix.reindexAlgEquiv ℂ ℂ e
  let P : Table Vtx (order k) := fun i => f (A i)
  have he (i j) (h : board.graph.Adj i j) : P i * P j = 0 := by
    unfold P
    rw [← map_mul, hA.edge i j h, map_zero]
  refine ⟨P, ⟨fun i => ⟨?_, ?_⟩, fun _ _ _ => trivial,
    fun i j h => norm_le_zero_iff.mpr (he i j h)⟩, ?_⟩
  · change (reindex e e (A i))ᴴ = reindex e e (A i)
    rw [conjTranspose_reindex, hA.symm]
  · unfold P
    rw [← map_mul, hA.idem]
  · have hr (i) : (P i).rank = (A i).rank := rank_reindex e e (A i)
    unfold totalRank
    simp_rw [hr]
    exact ht

theorem bd_near (k : ℕ) : common k ≤ packingRank board.graph (order k) := by
  obtain ⟨P,hp,ht⟩ := bd_table k
  have he : totalRank P = common k := Nat.add_right_cancel (ht.trans (common_spec k).symm)
  exact he ▸ hp.le_peakRank

theorem bd_strict (m : ℕ) (hm : 0 < m) : packingRank board.graph m < 1118 * m := by
  let r := packingRank board.graph m
  have hr : 0 < r := hm.trans_le (dim_le_packingRank _ _)
  have hp : Proj ℂ graphᶜ (Fintype.card Vtx * r + m) r := by
    rw [graph_compl, proj_complex]
    exact representation_of_packing (G := board.graph) le_rfl
  obtain ⟨t,ht,hr'⟩ := projective_bound hr hp
  rw [vertex_count] at ht
  rw [← Nat.add_left_cancel ht] at hr'
  exact hr'

/-- The BD endpoint is integral and no positive dimension attains it. -/
theorem bd_endpoint : packingNumber board.graph = 1118 := by
  apply le_antisymm
  · refine packingNumber_le fun m hm => (div_le_iff₀ (by positivity)).mpr ?_
    exact_mod_cast (bd_strict m hm).le
  · have hg : Tendsto (fun k => (order k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp order_grows.tendsto_atTop
    have ht : Tendsto (fun k => (1118 : ℝ) - 8 / order k) atTop (𝓝 1118) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (1118 : ℝ))).sub (hg.const_div_atTop 8)
    apply le_of_tendsto ht
    apply Eventually.of_forall
    intro k
    have hm : 0 < order k := lt_of_lt_of_le (by decide) (order_ge k)
    apply le_trans _ (packingRatio_le board.graph hm)
    have hc : (common k : ℝ) + 8 = 1118 * order k := by exact_mod_cast common_spec k
    have hl : (common k : ℝ) ≤ packingRank board.graph (order k) := by exact_mod_cast bd_near k
    have hp : 0 < (order k : ℝ) := by exact_mod_cast hm
    field_simp
    linarith

theorem bd_nonattainment : ¬ PackingAttained board.graph := by
  rintro ⟨m,hm,he⟩
  rw [bd_endpoint, div_eq_iff (by positivity)] at he
  have := bd_strict m hm
  exact this.ne (by exact_mod_cast he)

/-- First budget crossing at each selected common rank. -/
theorem bd_budget (k : ℕ) : packingBudget board.graph (common k) = order k := by
  apply le_antisymm
  · exact Nat.sInf_le (s := {m | 0 < m ∧ common k ≤ packingRank board.graph m})
      ⟨lt_of_lt_of_le (by decide) (order_ge k), bd_near k⟩
  · obtain ⟨hp,ht⟩ := packingBudget_spec board.graph (common_pos k)
    have := ht.trans_lt (bd_strict _ hp)
    have := common_spec k
    omega

theorem bd_dimension (k : ℕ) : rankDimension graphᶜ (common k) = budget k := by
  rw [graph_compl, rankDimension_transfer board.graph (common_pos k), vertex_count,
    bd_budget, budget]

theorem bd_xi : xiF graphᶜ = value := by
  rw [graph_compl, xiF_transfer, vertex_count, bd_endpoint, value, one_div]
  norm_num

theorem bd_unattained : ¬ Attained graphᶜ := by
  rw [graph_compl, attained_transfer_iff]
  exact bd_nonattainment

theorem bd_gap (k : ℕ) :
    ((rankDimension graphᶜ (common k) : ℝ) / common k - xiF graphᶜ) * (1118 * common k) = 8 := by
  have ht := transfer_gap board.graph (order k) (common_pos k)
  rw [bd_dimension, graph_compl, budget]
  rw [vertex_count, bd_endpoint] at ht
  rw [ht]
  have hc : (common k : ℝ) + 8 = 1118 * order k := by exact_mod_cast common_spec k
  linarith

theorem complex_sharp : Sharp (Proj ℂ graphᶜ) := by
  refine sharp_of_bounds (fun _ _ => projective_bound) ?_
  intro k
  rw [proj_complex, ← bd_dimension]
  exact rankDimension_spec _ _

end TreeRank.Binary
end

/-!
# Inverse-linear loss for a rational unattained common graph value

Theorem `TreeRank.section16` states the existence result without reference
to the construction. The explicit graph is `TreeRank.Binary.graph`.

D. Ganz, Real algebraic closure and universality of fractional graph ranks,
Hexagon 2612.09426v1, section 16, p. 51.
-/

noncomputable section
namespace TreeRank
open Filter
open scoped Topology

universe u
variable {V : Type} [Fintype V]

set_option synthInstance.maxSize 2048 in
theorem Binary.simultaneous : Simultaneous.{u} Binary.graph where
  size := Binary.graph_order
  edges := Binary.graph_edges
  real_model := Binary.proj_sharp ℝ
  complex_model := Binary.complex_sharp
  fields K _ hk := by
    let := (show NeZero (2 : K) from ⟨fun h => hk ((char_iff K).mp h)⟩)
    exact Binary.fit_sharp K
  union_model := Binary.all_sharp
  field_infimum := Binary.across_eq
  every_fit K _ D r hr h := Binary.all_sharp.{u}.lower D r hr ⟨K, inferInstance, h⟩
  exceptional := Binary.char_two_gap

/-- An affirmative answer to the existential question in section 16.
The optimum is nonintegral rational. The equality on the chosen ranks
is for the minimum at that rank in every indicated model. -/
theorem section16 :
    (∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W), Simultaneous.{u} G) ∧
    value = ((3626793 / 1118 : ℚ) : ℝ) ∧ 3244 < value ∧ value < 3245 ∧
    StrictMono common ∧ (∀ k, 0 < common k) ∧ Tendsto common atTop atTop ∧
    (∀ k, (budget k : ℝ) / common k = value + 8 / (1118 * (common k : ℝ))) ∧
    Tendsto (fun k => (budget k : ℝ) / common k) atTop (𝓝 value) :=
  ⟨⟨_,_,_,Binary.simultaneous⟩, rational_value.1, rational_value.2.1, rational_value.2.2,
    common_grows, common_pos, common_grows.tendsto_atTop, inverse_loss, limit⟩

/-- The minima and errors at each rank, with the four model choices spelled out. -/
theorem same_ranks :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
      Fintype.card W = 6489 ∧ Nat.card G.edgeSet = 5257050 ∧
      ∀ M : ℕ → ℕ → Prop, (M = Proj ℝ Gᶜ ∨ M = Proj ℂ Gᶜ ∨ M = AnyFit.{u} G ∨
        ∃ (K : Type u) (_ : Field K), ringChar K ≠ 2 ∧ M = Fit K G) →
        infimum M = 3244 + 1 / 1118 ∧ infimum M ∉ ratioSet M ∧
        (∀ D r, 0 < r → M D r → infimum M + 1 / (1118 * (r : ℝ)) ≤ (D : ℝ) / r) ∧
        ∀ k, IsLeast {D | M D (common k)} (budget k) ∧
          (budget k : ℝ) / common k - infimum M = 8 / (1118 * (common k : ℝ)) := by
  have h := Binary.simultaneous.{u}
  refine ⟨_, _, Binary.graph, h.size, h.edges, ?_⟩
  intro M hm
  have hs : Sharp M := by
    rcases hm with rfl | rfl | rfl | ⟨K, inst, hk, rfl⟩
    · exact h.real_model
    · exact h.complex_model
    · exact h.union_model
    · exact h.fields K hk
  refine ⟨hs.endpoint, hs.no_min, ?_, fun k => ⟨hs.minimum k, (hs.at_rank k).2⟩⟩
  rw [hs.endpoint]
  exact hs.lower

end TreeRank
end
