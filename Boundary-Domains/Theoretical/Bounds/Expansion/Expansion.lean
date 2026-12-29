import Statement.Bounds.Sparse.Graph

/-! # From edge expansion to an energy estimate

The coarea argument is a finite induction. Subtracting the least positive
height removes at least one vertex of the support and accounts for its cut.
-/

noncomputable section
namespace BoundaryDomains.Bounds

open scoped Classical
variable {ι : Type*} {S : Finset ι} {T : Finset (ι × ι)} {h D : ℝ}

theorem mark_sum (S : Finset ι) (i : ι) (hi : i ∈ S) (g : ι → ℝ) :
    ∑ j ∈ S, mark {i} j * g j = g i := by
  simp [mark,ite_mul,hi]

theorem Expansion.incidence (hex : Expansion S T h D)
    (g : ι → ℝ) (hg : ∀ i ∈ S, 0 ≤ g i) :
    ∑ e ∈ T, (g e.1 + g e.2) ≤ D * ∑ i ∈ S, g i := by
  have he (e : ι × ι) (he : e ∈ T) :
      g e.1 + g e.2 = ∑ i ∈ S, (mark {e.1} i + mark {e.2} i)*g i := by
    simp_rw [add_mul,Finset.sum_add_distrib]
    rw [mark_sum _ _ (hex.endpoints e he).1,mark_sum _ _ (hex.endpoints e he).2]
  rw [Finset.sum_congr rfl he,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hex.degree i hi) (hg i hi)

theorem Expansion.count (hex : Expansion S T h D) :
    2*(T.card:ℝ) ≤ (S.card:ℝ)*D := by
  have ha := hex.incidence (fun _ => 1) (fun _ _ => zero_le_one)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at ha
  linarith

theorem Expansion.coarea (hex : Expansion S T h D) (g : ι → ℝ)
    (hg : ∀ i ∈ S, 0 ≤ g i) (hs : 2*(S.filter fun i => 0 < g i).card ≤ S.card) :
    h*(∑ i ∈ S, g i) ≤ ∑ e ∈ T, |g e.1 - g e.2| := by
  suffices aux : ∀ n : ℕ, ∀ f : ι → ℝ, (∀ i ∈ S, 0 ≤ f i) →
      (S.filter fun i => 0 < f i).card ≤ n → 2*n ≤ S.card →
      h*(∑ i ∈ S, f i) ≤ ∑ e ∈ T, |f e.1 - f e.2| from aux _ g hg le_rfl hs
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hf hn hh
    let U := S.filter fun i => 0 < f i
    have hsub : U ⊆ S := Finset.filter_subset _ _
    have hz (i : ι) (hi : i ∈ S) (hu : i ∉ U) : f i = 0 := by
      exact le_antisymm (le_of_not_gt fun h => hu (Finset.mem_filter.mpr ⟨hi,h⟩)) (hf i hi)
    by_cases hem : U.Nonempty
    case neg =>
      have h₀ : ∑ i ∈ S, f i = 0 := Finset.sum_eq_zero fun i hi =>
        hz i hi (fun h => hem ⟨i,h⟩)
      rw [h₀,mul_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    obtain ⟨j,hj,hmin⟩ := U.exists_min_image f hem
    have hjp : 0 < f j := (Finset.mem_filter.mp hj).2
    let b := fun i => f i - f j * mark U i
    have h₁ (i : ι) (hi : i ∈ S) : 0 ≤ b i := by
      by_cases hu : i ∈ U
      · simpa [b,mark,hu] using sub_nonneg.mpr (hmin i hu)
      · simp [b,mark,hu,hz i hi hu]
    have h₂ : (S.filter fun i => 0 < b i) ⊆ U.erase j := by
      intro i hi
      obtain ⟨hi,hb⟩ := Finset.mem_filter.mp hi
      by_cases hu : i ∈ U
      · refine Finset.mem_erase.mpr ⟨?_,hu⟩
        intro hij
        subst i
        simp [b,mark,hj] at hb
      · simp [b,mark,hu,hz i hi hu] at hb
    have ht : (U.erase j).card < n :=
      (Finset.card_erase_lt_of_mem hj).trans_le hn
    have h₃ := ih _ ht b h₁ (Finset.card_le_card h₂) (by omega)
    have h₄ := mul_le_mul_of_nonneg_left (hex.boundary U hsub
      ((Nat.mul_le_mul_left 2 hn).trans hh)) hjp.le
    have hv : ∑ i ∈ S, b i = (∑ i ∈ S, f i) - f j * U.card := by
      have hm : ∑ i ∈ S, mark U i = (U.card:ℝ) := by
        simp only [mark,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
        rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hsub]
      simp only [b,Finset.sum_sub_distrib,← Finset.mul_sum,hm]
    have he (e : ι × ι) (he : e ∈ T) :
        |f e.1 - f e.2| = |b e.1 - b e.2| + f j * |mark U e.1 - mark U e.2| := by
      obtain ⟨hu,hv⟩ := hex.endpoints e he
      by_cases hx : e.1 ∈ U <;> by_cases hy : e.2 ∈ U
      · simp [b,mark,hx,hy]
      · simp [b,mark,hx,hy,hz _ hv hy,abs_of_nonneg (hf _ hu),
          abs_of_nonneg (sub_nonneg.mpr (hmin _ hx))]
      · simp [b,mark,hx,hy,hz _ hu hx,abs_of_nonneg (hf _ hv),
          abs_of_nonpos (sub_nonpos.mpr (hmin _ hy))]
      · simp [b,mark,hx,hy]
    rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [hv] at h₃
    linarith

/-- Squared coarea and Cauchy–Schwarz, with every edge counted once. -/
theorem Expansion.small_support (hex : Expansion S T h D) (g : ι → ℝ)
    (hs : 2*(S.filter fun i => 0 < g i ^ 2).card ≤ S.card) :
    ∑ i ∈ S, g i ^ 2 ≤ (2*D/h^2) * ∑ e ∈ T, (g e.1 - g e.2)^2 := by
  let a := ∑ i ∈ S, g i ^ 2
  let b := ∑ e ∈ T, (g e.1 - g e.2)^2
  have ha : 0 ≤ a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD := hex.nonnegative
  have hh := hex.positive
  have h₀ := hex.coarea (fun i => g i ^ 2) (fun _ _ => sq_nonneg _) hs
  have h₁ : (h*a)^2 ≤ b * ∑ e ∈ T, (g e.1 + g e.2)^2 := by
    refine (pow_le_pow_left₀ (mul_nonneg hh.le ha) h₀ 2).trans ?_
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul T
      (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) ?_
    intro e _
    rw [sq_abs]
    exact le_of_eq (by ring)
  have h₂ : ∑ e ∈ T, (g e.1 + g e.2)^2 ≤ 2*D*a := by
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (hex.incidence (fun i => g i ^ 2) (fun _ _ => sq_nonneg _)) (by norm_num : (0:ℝ) ≤ 2))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ => by nlinarith [sq_nonneg (g e.1 - g e.2)]
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ hb)
  change a ≤ 2*D/h^2*b
  rcases ha.eq_or_lt with hz | hp
  · rw [← hz]
    positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hp
  linarith

/-- A median of a finite collection, without any distinctness assumption. -/
theorem finite_median (S : Finset ι) (f : ι → ℝ) :
    ∃ c : ℝ, 2*(S.filter fun i => c < f i).card ≤ S.card ∧
      2*(S.filter fun i => f i < c).card ≤ S.card := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0,by simp⟩
  let above := fun c => S.filter fun i => c < f i
  let A := S.filter fun i => 2*(above (f i)).card ≤ S.card
  have ha : A.Nonempty := by
    obtain ⟨i,hi,hmax⟩ := S.exists_max_image f hs
    have ht : above (f i) = ∅ := Finset.filter_eq_empty_iff.mpr fun j hj => (hmax j hj).not_gt
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,by simp [ht]⟩⟩
  obtain ⟨i,hi,hmin⟩ := A.exists_min_image f ha
  refine ⟨f i,(Finset.mem_filter.mp hi).2,?_⟩
  let L := S.filter fun j => f j < f i
  by_contra! hbad
  have hl : L.Nonempty := Finset.card_pos.mp (by change S.card < 2*L.card at hbad; omega)
  obtain ⟨j,hj,hmax⟩ := L.exists_max_image f hl
  have hd : Disjoint L (above (f j)) :=
    Finset.disjoint_left.mpr fun _ hx hy => (hmax _ hx).not_gt (Finset.mem_filter.mp hy).2
  have hc : L.card + (above (f j)).card ≤ S.card := by
    rw [← Finset.card_union_of_disjoint hd]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..))
  have hu : j ∈ A := by
    change S.card < 2*L.card at hbad
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,by omega⟩
  exact (hmin j hu).not_gt (Finset.mem_filter.mp hj).2

theorem mean_minimizes (S : Finset ι) (f : ι → ℝ) (c : ℝ) :
    ∑ i ∈ S, (f i - (S.card:ℝ)⁻¹ * ∑ j ∈ S, f j)^2 ≤ ∑ i ∈ S, (f i - c)^2 := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp
  let m := (S.card:ℝ)⁻¹ * ∑ j ∈ S, f j
  have hn : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have h₀ : ∑ i ∈ S, (f i-m) = 0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    unfold m
    rw [mul_inv_cancel_left₀ hn.ne',sub_self]
  have he (i : ι) : (f i-c)^2 = (f i-m)^2 + 2*(m-c)*(f i-m) + (m-c)^2 := by ring
  simp_rw [he,Finset.sum_add_distrib,← Finset.mul_sum,h₀,mul_zero,add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem Expansion.poincare (hex : Expansion S T h D) :
    Poincare S T (2*D/h^2) := by
  intro f
  obtain ⟨c,h₁,h₂⟩ := finite_median S f
  let u := fun i => max (f i-c) 0
  let v := fun i => max (c-f i) 0
  have hu : 2*(S.filter fun i => 0 < u i ^ 2).card ≤ S.card := by
    refine le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)) h₁
    intro i hi
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi,lt_of_not_ge fun he => by
      simp [u,max_eq_right (sub_nonpos.mpr he)] at hp⟩
  have hv : 2*(S.filter fun i => 0 < v i ^ 2).card ≤ S.card := by
    refine le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)) h₂
    intro i hi
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi,lt_of_not_ge fun he => by
      simp [v,max_eq_right (sub_nonpos.mpr he)] at hp⟩
  have hsum (i : ι) : (f i-c)^2 = u i^2+v i^2 := by
    unfold u v
    rcases le_total (f i) c with hl | hr
    · rw [max_eq_right (sub_nonpos.mpr hl), max_eq_left (sub_nonneg.mpr hl)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr hr), max_eq_right (sub_nonpos.mpr hr)]
      ring
  have he (i j : ι) : (u i-u j)^2 + (v i-v j)^2 ≤ (f i-f j)^2 := by
    have hu₀ (i : ι) : 0 ≤ u i := le_max_right _ _
    have hv₀ (i : ι) : 0 ≤ v i := le_max_right _ _
    nlinarith only [hsum i, hsum j, mul_nonneg (hu₀ i) (hu₀ j), mul_nonneg (hv₀ i) (hv₀ j),
      mul_nonneg (hu₀ i) (hv₀ j), mul_nonneg (hv₀ i) (hu₀ j),
      show (f i-c)*(f j-c) = (u i-v i)*(u j-v j) by
        have hrepr (i : ι) : f i-c = u i-v i := by
          unfold u v
          rcases le_total (f i) c with hl | hr
          · rw [max_eq_right (sub_nonpos.mpr hl),max_eq_left (sub_nonneg.mpr hl)]
            ring
          · rw [max_eq_left (sub_nonneg.mpr hr),max_eq_right (sub_nonpos.mpr hr),sub_zero]
        rw [hrepr i,hrepr j]]
  refine (mean_minimizes S f c).trans ?_
  simp_rw [hsum,Finset.sum_add_distrib]
  refine (add_le_add (hex.small_support u hu) (hex.small_support v hv)).trans ?_
  rw [← mul_add,← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => he e.1 e.2)
    (div_nonneg (mul_nonneg (by norm_num) hex.nonnegative) (sq_nonneg _))

theorem cluster_of_expansion {k : ℕ} (hk : 2 ≤ k)
    (U : Fin k → Finset (Fin k × Fin k))
    (he : ∀ i, Expansion (partners i) (U i) h D) :
    ClusterTests U (2*D/h^2) D := by
  have hD := (he ⟨0,by omega⟩).nonnegative
  refine ⟨hk,by positivity,hD,?_,?_,fun i => (he i).poincare⟩
  · intro i e he'
    have ht := (he i).endpoints e he'
    simpa [partners,ne_comm] using ht
  · intro i
    have hcard : ((partners i).card:ℝ) = (k:ℝ)-1 := by
      simp [partners,Finset.card_erase_of_mem,Nat.cast_sub (show 1 ≤ k by omega)]
    rw [← hcard]
    exact (he i).count

end BoundaryDomains.Bounds
