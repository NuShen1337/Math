import Theoretical.Quantum.OrderedGramSDP

open scoped BigOperators ComplexOrder

namespace NPOracle.OrderedGramSDP

open PhaseGram OrderedAdversary

variable {a r : Nat} {width : Nat → Nat} {p : ℝ}

private theorem gram_diagonal (F : FeasiblePoint a width r p) (i : Fin (a + 1)) (t : Fin (r + 1)) :
    F.gram t i i = 1 := by
  induction t using Fin.induction with
  | zero => exact F.start i i
  | succ t ih =>
    rw [← F.queried t]
    rw [← F.split t] at ih
    simpa only [Matrix.sum_apply, twistGram, Matrix.of_apply, Bool.xor_self, Bool.false_eq_true, ite_false] using ih

private theorem gram_psd (F : FeasiblePoint a width r p) (t : Fin (r + 1)) :
    (F.gram t).PosSemidef := by
  refine Fin.lastCases ?_ (fun s => ?_) t
  · rw [← F.measurement_sum]
    exact Matrix.posSemidef_sum _ fun c _ => F.measurement_psd c
  · rw [← F.split]
    exact Matrix.posSemidef_sum _ fun w _ => F.sector_psd s w

private theorem diag_nonneg (M : RankMatrix a) (h : M.PosSemidef) (i : Fin (a + 1)) :
    0 ≤ (M i i).re := by
  rw [← gram_columns M h]
  change 0 ≤ RCLike.re (inner ℂ (gramColumns M i) (gramColumns M i))
  rw [inner_self_eq_norm_sq]
  positivity

private theorem entry_bound (M : RankMatrix a) (h : M.PosSemidef)
    (hdiag : ∀ i, (M i i).re ≤ 1) (i j : Fin (a + 1)) :
    ‖M i j‖ ≤ 1 := by
  have hnorm (k : Fin (a + 1)) : ‖gramColumns M k‖ ≤ 1 := by
    have hd := hdiag k
    rw [← gram_columns M h] at hd
    change RCLike.re (inner ℂ (gramColumns M k) (gramColumns M k)) ≤ 1 at hd
    rw [inner_self_eq_norm_sq] at hd
    exact le_of_sq_le_sq (by simpa using hd) (by norm_num)
  calc
    ‖M i j‖ = ‖inner ℂ (gramColumns M i) (gramColumns M j)‖ := by
      conv_lhs => rw [← gram_columns M h, Matrix.gram_apply]
    _ ≤ ‖gramColumns M i‖ * ‖gramColumns M j‖ := norm_inner_le_norm _ _
    _ ≤ 1 := by simpa using mul_le_mul (hnorm i) (hnorm j) (norm_nonneg _) (by norm_num)

private theorem component_bound {S : Type} [Fintype S] (M : S → RankMatrix a)
    (h : ∀ s, (M s).PosSemidef) (htotal : ∀ i, (∑ s, M s) i i = 1)
    (s : S) (i j : Fin (a + 1)) : ‖M s i j‖ ≤ 1 := by
  classical
  apply entry_bound _ (h s) _ i j
  intro k
  have he := congrArg Complex.re (htotal k)
  rw [Matrix.sum_apply, Complex.re_sum] at he
  exact (Finset.single_le_sum (fun w _ => diag_nonneg (M w) (h w) k) (Finset.mem_univ s)).trans he.le

private abbrev Coordinates (a r : Nat) (width : Nat → Nat) :=
  ℝ × (Fin (r + 1) → RankMatrix a) × ((t : Fin r) → LegalWord a (width t.val) → RankMatrix a) ×
    (Bool → RankMatrix a)

private def feasibleCoordinates : Set (Coordinates a r width) :=
  {x | 0 ≤ x.1 ∧
    (∀ i j, x.2.1 0 i j = 1) ∧
    (∀ t w, (x.2.2.1 t w).PosSemidef) ∧
    (∀ t, ∑ w, x.2.2.1 t w = x.2.1 t.castSucc) ∧
    (∀ t, ∑ w, twistGram w.val (x.2.2.1 t w) = x.2.1 t.succ) ∧
    (∀ c, (x.2.2.2 c).PosSemidef) ∧
    (∑ c, x.2.2.2 c = x.2.1 (Fin.last r)) ∧
    (∀ i, x.1 ≤ (x.2.2.2 (parityLabel i) i i).re)}

private theorem feasible_mem_coordinates (F : FeasiblePoint a width r p) (hp : 0 ≤ p) :
    (p, F.gram, F.sector, F.measurement) ∈ feasibleCoordinates :=
  ⟨hp, F.start, F.sector_psd, F.split, F.queried, F.measurement_psd, F.measurement_sum, F.success⟩

private def pointFromCoordinates (x : Coordinates a r width) (hx : x ∈ feasibleCoordinates) :
    FeasiblePoint a width r x.1 :=
  ⟨x.2.1, x.2.2.1, x.2.2.2, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1,
    hx.2.2.2.2.2.1, hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2⟩

private theorem isClosed_forall {X I : Type} [TopologicalSpace X] (Q : I → X → Prop)
    (h : ∀ i, IsClosed {x | Q i x}) : IsClosed {x | ∀ i, Q i x} := by
  convert isClosed_iInter h using 1
  ext x
  simp

private theorem continuous_twist (word : Fin (a + 1) → Bool) :
    Continuous (twistGram word) := by
  change Continuous (fun M => twistGram word M)
  simp_rw [twist_gram_eq_conj]
  fun_prop

private theorem feasible_coordinates_closed : IsClosed (feasibleCoordinates (a := a) (r := r) (width := width)) := by
  unfold feasibleCoordinates
  refine .inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ ?_))))))
  · exact isClosed_le continuous_const continuous_fst
  · apply isClosed_forall
    intro i
    apply isClosed_forall
    intro j
    exact isClosed_eq (by fun_prop) continuous_const
  · apply isClosed_forall
    intro t
    apply isClosed_forall
    intro w
    exact Matrix.posSemidef_is_closed.preimage (by fun_prop)
  · apply isClosed_forall
    intro t
    exact isClosed_eq (by fun_prop) (by fun_prop)
  · apply isClosed_forall
    intro t
    exact isClosed_eq (continuous_finsetSum _ fun w _ => (continuous_twist w.val).comp (by fun_prop)) (by fun_prop)
  · apply isClosed_forall
    intro c
    exact Matrix.posSemidef_is_closed.preimage (by fun_prop)
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · apply isClosed_forall
    intro i
    exact isClosed_le continuous_fst (by fun_prop)

private theorem feasible_coordinates_compact : IsCompact (feasibleCoordinates (a := a) (r := r) (width := width)) := by
  let bounded : Set (RankMatrix a) := (Metric.closedBall (0 : ℂ) 1).matrix
  have hb : IsCompact bounded := (isCompact_closedBall _ _).matrix
  have hbox : IsCompact
      ((Set.Icc (0 : ℝ) 1).prod
        ((Set.pi Set.univ fun _ : Fin (r + 1) => bounded).prod
        ((Set.pi Set.univ fun t : Fin r => Set.pi Set.univ fun _ : LegalWord a (width t.val) => bounded).prod
          (Set.pi Set.univ fun _ : Bool => bounded)))) :=
    isCompact_Icc.prod ((isCompact_univ_pi fun _ => hb).prod
      ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hb).prod
        (isCompact_univ_pi fun _ => hb)))
  apply hbox.of_isClosed_subset feasible_coordinates_closed
  intro x hx
  let F := pointFromCoordinates x hx
  have hm (c : Bool) (i j : Fin (a + 1)) : ‖F.measurement c i j‖ ≤ 1 :=
    component_bound F.measurement F.measurement_psd (fun i => F.measurement_sum ▸ gram_diagonal F i (Fin.last r)) c i j
  refine ⟨⟨hx.1, (F.success 0).trans ((Complex.re_le_norm _).trans (hm _ _ _))⟩, ?_, ?_, ?_⟩
  · intro t _ i j
    apply mem_closedBall_zero_iff.mpr
    exact entry_bound _ (gram_psd F t) (fun k => by rw [gram_diagonal F k t]; norm_num) i j
  · intro t _ w _ i j
    apply mem_closedBall_zero_iff.mpr
    exact component_bound (F.sector t) (F.sector_psd t) (fun k => F.split t ▸ gram_diagonal F k t.castSucc) w i j
  · intro c _ i j
    exact mem_closedBall_zero_iff.mpr (hm c i j)

private theorem zero_phase_achieves : PhaseAchieves a width r 0 := by
  let P : PhasePlan Unit a width :=
    { initial := WithLp.toLp 2 fun _ => 1
      unit_initial := by rw [EuclideanSpace.norm_eq]; simp
      cuts := fun _ _ => []
      bounded := fun _ _ => Nat.zero_le _
      post := fun _ => LinearIsometry.id }
  exact ⟨Unit, inferInstance, P, fun _ => false, fun _ => eventProbability_nonneg _ _⟩

/-- The fixed-schedule SDP attains its optimum, and feasibility is exactly the
interval of real lower bounds on that optimum. -/
theorem gram_sdp_attains :
    ∃ best : ℝ, Nonempty (FeasiblePoint a width r best) ∧
      ∀ q, Nonempty (FeasiblePoint a width r q) ↔ q ≤ best := by
  have h0 : (feasibleCoordinates (a := a) (r := r) (width := width)).Nonempty := by
    obtain ⟨F⟩ := feasible_of_phase_achieves (a := a) (width := width) (r := r) zero_phase_achieves
    exact ⟨_, feasible_mem_coordinates F le_rfl⟩
  obtain ⟨x, hx, hmax⟩ := feasible_coordinates_compact.exists_isMaxOn h0 continuous_fst.continuousOn
  let F := pointFromCoordinates x hx
  refine ⟨x.1, ⟨F⟩, fun q => ⟨?_, ?_⟩⟩
  · rintro ⟨Q⟩
    by_cases hq : 0 ≤ q
    · exact hmax (feasible_mem_coordinates Q hq)
    · exact (le_of_not_ge hq).trans hx.1
  · intro hq
    exact ⟨{ F with success := fun i => hq.trans (F.success i) }⟩

end NPOracle.OrderedGramSDP
