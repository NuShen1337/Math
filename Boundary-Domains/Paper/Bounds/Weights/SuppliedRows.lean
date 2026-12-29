import Paper.Bounds.Weights.WeightedRealization
import Paper.Bounds.Frames.GroupBudget

/-! # The Gram cost for any choice of the internal graphs in III 8.1 -/

noncomputable section
namespace BoundaryDomains.Bounds.Weighted

open Matrix Finset Worst
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {K : Type} [RCLike K] {k r n : ℕ} {d ε t : ℝ}

/-- A zero target on every hard edge lets us work directly on the vertices.
There is no factor for the size of a hard component. -/
theorem zero_edge_budget {V : Type} [Fintype V] {s Δ : ℕ}
    (G : Test V s Δ) (X : Frames K n (fun _ : V => r)) (hx : Ortho X)
    (hz : ∀ x y, y ∈ G.adj x → G.fixed x y = true → cross X (x,y) = 0)
    (he : 0 < ε) :
    gramCost G X ε ≤ ⌈(((Δ + 1) * r : ℕ) : ℝ) * (1 + 1 / ε)⌉₊ := by
  obtain ⟨E,hm,-,-⟩ := edge_list G
  let S := fun v => insert v (G.adj v)
  have hc : Covers S E := by
    refine ⟨fun v => mem_insert_self _ _,fun e h => ?_⟩
    have h' := (hm e).mp h
    exact ⟨mem_insert_of_mem (G.symmetric _ _ h'),mem_insert_of_mem h'⟩
  have hb (v) : load (fun _ => r) S v ≤ (Δ+1)*r := by
    simp only [load, S, sum_const, smul_eq_mul, card_insert_of_notMem (G.loopless v)]
    exact Nat.mul_le_mul_right r (Nat.succ_le_succ (G.degree v))
  obtain ⟨Y,θ,hy,-,ht⟩ := error_at_budget X hx S E hc hb he (Nat.le_ceil _)
  refine GramFits.cost (Y := Y) ⟨hy,fun u v h => ?_⟩
  obtain ⟨-,-,hxy,hh,-⟩ := ht (u,v) ((hm _).mpr h)
  refine ⟨fun hf => ?_,hh⟩
  rw [hxy,hz _ _ h hf,smul_zero]

/-- The edge sets are supplied first. Their ordinary degree and cut counts
suffice for the whole window curve, including isolated rows. -/
theorem for_internal_graphs {B : Block ℝ k k} (hk : 0 < k) (hb : B.PosSemidef)
    (hd : ∀ i, ∑ j, B i j = d) (hd' : 0 < d) (ht : t = (k:ℝ)*d/B.trace)
    (w : Fin k → Fin k → ℕ)
    (hw : ∀ i j, (w i j:ℝ) = B i j - (if i = j then B i i else 0))
    (T : Fin k → Finset (CopyIndex k × CopyIndex k))
    (ha : ∀ i e, e ∈ T i → e.1 ∈ copies w i ∧ e.2 ∈ copies w i)
    (hne : ∀ i e, e ∈ T i → e.1 ≠ e.2)
    (hdeg : ∀ i, ∀ x ∈ copies w i,
      (((T i).filter fun e => e.1 = x ∨ e.2 = x).card : ℝ) ≤ 20)
    (hcut : ∀ i, ∀ U ⊆ copies w i, 2 * U.card ≤ (copies w i).card →
      (1/10:ℝ) * U.card ≤ (((T i).filter fun e => ¬ (e.1 ∈ U ↔ e.2 ∈ U)).card : ℝ)) :
    ∃ G : Test (↥(labels w)) 2 21,
      (∀ x y, y ∈ G.adj x ↔ y.val ∈ adjacent T x.val) ∧
      (∀ x y, G.fixed x y = true ↔ matched x.val = matched y.val) ∧
      ∀ (F : Type) [RCLike F] (n r : ℕ), 0 < r → ∀ (X : Fin k → Block F n r),
        (∀ i, (X i)ᴴ * X i = 1) →
        (∀ i j, i ≠ j → 0 < B i j → (X i)ᴴ * X j = 0) →
        (let Z : Frames F n (fun _ : ↥(labels w) => r) := fun v => X v.val.1
         ((n:ℝ) = r*t → gramCost G Z 0 = n) ∧
         ∀ ε : ℝ, 0 ≤ ε →
           (r:ℝ)*t/(1+(t-1)*(24*4000*20*ε)) ≤ (gramCost G Z ε:ℝ) ∧
           gramCost G Z ε ≤ n ∧
           (0 < ε → gramCost G Z ε ≤ ⌈((22*r : ℕ):ℝ)*(1+1/ε)⌉₊)) := by
  have hx (i) : Expansion (copies w i) (T i) (1/10) 20 := by
    exact expansion_from_cuts (by norm_num) (by norm_num) (ha i) (hne i) (hdeg i) (hcut i)
  obtain ⟨G,hG,hf⟩ := test_graph w hx
  obtain ⟨htr,ht',-⟩ := parameter hk hb hd hd' hw ht
  refine ⟨G,hG,hf,?_⟩
  intro F _ n r hr X hX ho
  let Z : Frames F n (fun _ : ↥(labels w) => r) := fun v => X v.val.1
  have hZ : Ortho Z := fun _ => hX _
  have hM (i j) (h : 0 < w i j) : (X i)ᴴ * X j = 0 := by
    have hne' : i ≠ j := by
      rintro rfl
      rw [(symm_weights hb hw).1] at h
      omega
    have hu : 0 < (w i j:ℝ) := by exact_mod_cast h
    rw [hw,ite_eq_right hne',sub_zero] at hu
    exact ho i j hne' hu
  have hl (ε : ℝ) (he : 0 ≤ ε) :
      (r:ℝ)*t/(1+(t-1)*(24*4000*20*ε)) ≤ (gramCost G Z ε:ℝ) := by
    refine le_trans (le_of_eq ?_) (input_lower hk hr hb hd hd' hw he hne hx hG hf X hX hM)
    rw [ht]
    have hd₁ : 0 < 1 + ((k:ℝ)*d/B.trace-1)*(24*4000*20*ε) := by
      rw [← ht]
      have : 0 ≤ t - 1 := sub_nonneg.mpr ht'
      positivity
    have hd₂ : 0 < B.trace + ((k:ℝ)*d-B.trace)*(24*4000*20*ε) := by
      have : 0 ≤ (k:ℝ)*d - B.trace := sub_nonneg.mpr (by
        rw [ht] at ht'
        exact (one_le_div htr).mp ht')
      positivity
    rw [div_eq_div_iff hd₁.ne' hd₂.ne']
    field_simp
  constructor
  · intro hn
    refine le_antisymm (exact_cost Z hZ le_rfl) (Nat.cast_le (α := ℝ) |>.mp ?_)
    rw [hn]
    simpa only [mul_zero,add_zero,div_one] using hl 0 le_rfl
  · intro ε he
    refine ⟨hl ε he,exact_cost Z hZ he,fun hp => zero_edge_budget G Z hZ ?_ hp⟩
    intro x y hy hy'
    obtain ⟨hxy,hv⟩ := (hard_neighbor_iff hG hf x y).mp (mem_filter.mpr ⟨hy,hy'⟩)
    have hu : x.val.2.2 < w x.val.1 x.val.2.1 := (off_label hxy).mp x.property
    change (X x.val.1)ᴴ * X y.val.1 = 0
    rw [hv]
    exact hM _ _ (Nat.zero_lt_of_lt hu)

end BoundaryDomains.Bounds.Weighted
