import Paper.Bounds.Weights.WeightWindow
import Paper.Bounds.Weights.CopyTests

/-! # Volume III, Theorem 8.1 for a single graph at all windows -/

noncomputable section
namespace BoundaryDomains.Bounds.Weighted

open Matrix Finset Worst
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {k r m n : ℕ} {K : Type} [RCLike K] {B : Block ℝ k k} {d ε t A : ℝ}
  {w : Fin k → Fin k → ℕ} {T : Fin k → Finset (CopyIndex k × CopyIndex k)}

theorem oriented_graph (hk : 0 < k) (hb : B.PosSemidef)
    (hi : ∀ i j, ∃ l : ℕ, (l:ℝ) = B i j)
    (hd : ∀ i, ∑ j, B i j = d) (hd' : 0 < d)
    (ht : t = (k:ℝ)*d/B.trace) :
    ∃ (w : Fin k → Fin k → ℕ) (T : Fin k → Finset (CopyIndex k × CopyIndex k))
      (G : Test (↥(labels w)) 2 21),
      (∀ i j, (w i j:ℝ) = B i j - (if i = j then B i i else 0)) ∧
      (labels w).card = ∑ i, max 1 (copies w i).card ∧
      (∀ i e, e ∈ T i → e.1 ≠ e.2) ∧
      (∀ i e, e ∈ T i → e.swap ∉ T i) ∧
      (∀ i, Expansion (copies w i) (T i) (1/10) 20) ∧
      (∀ x y, y ∈ G.adj x ↔ y.val ∈ adjacent T x.val) ∧
      (∀ x y, G.fixed x y = true ↔ matched x.val = matched y.val) ∧
      1 ≤ t ∧ t ≤ k ∧
      ∀ (K : Type) [RCLike K] (n r : ℕ), 0 < r → ∀ (X : Fin k → Block K n r),
        (∀ i, (X i)ᴴ * X i = 1) →
        (∀ i j, i ≠ j → 0 < B i j → (X i)ᴴ * X j = 0) →
        (let Z : Frames K n (fun _ : ↥(labels w) => r) := fun v => X v.val.1
         ((n:ℝ) = r*t → gramCost G Z 0 = n) ∧
         ∀ A : ℝ, 0 ≤ A → (n:ℝ) ≤ A*r*t → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
           (r:ℝ)*window t ε/(1+24*4000*20) ≤ (gramCost G Z ε:ℝ) ∧
             (gramCost G Z ε:ℝ) ≤ (A+173)*r*window t ε) := by
  obtain ⟨w,hw⟩ := off_weights B hi
  obtain ⟨T,hT,hs,hx⟩ := internal_oriented w
  obtain ⟨G,hG,hf⟩ := test_graph w hx
  obtain ⟨htr,ht',htk⟩ := parameter hk hb hd hd' hw ht
  refine ⟨w,T,G,hw,label_count w,hT,hs,hx,hG,hf,ht',htk,?_⟩
  intro K _ n r hr X hX ho
  let Z : Frames K n (fun _ : ↥(labels w) => r) := fun v => X v.val.1
  have hZ : Ortho Z := fun _ => hX _
  have hM (i j) (h : 0 < w i j) : (X i)ᴴ * X j = 0 := by
    have hne : i ≠ j := by
      rintro rfl
      rw [(symm_weights hb hw).1] at h
      omega
    have hu : 0 < (w i j:ℝ) := by exact_mod_cast h
    rw [hw,ite_eq_right hne,sub_zero] at hu
    exact ho i j hne hu
  constructor
  · intro hn
    refine le_antisymm (exact_cost Z hZ le_rfl) (Nat.cast_le (α := ℝ) |>.mp ?_)
    rw [hn,ht,← mul_div_assoc,← mul_assoc]
    have h := input_lower hk hr hb hd hd' hw (ε := 0) le_rfl hT hx hG hf X hX hM
    simpa only [mul_zero,add_zero] using h
  · intro A hA hn ε he he'
    exact ⟨(weighted_scale ht ht' htr he).trans
      (input_lower hk hr hb hd hd' hw he hT hx hG hf X hX hM),
      matching_upper G Z hZ hr hA hn ht' he he'⟩

theorem fixed_graph (hk : 0 < k) (hb : B.PosSemidef)
    (hi : ∀ i j, ∃ l : ℕ, (l:ℝ) = B i j)
    (hd : ∀ i, ∑ j, B i j = d) (hd' : 0 < d)
    (ht : t = (k:ℝ)*d/B.trace) :
    ∃ (w : Fin k → Fin k → ℕ) (T : Fin k → Finset (CopyIndex k × CopyIndex k))
      (G : Test (↥(labels w)) 2 21),
      (∀ i j, (w i j:ℝ) = B i j - (if i = j then B i i else 0)) ∧
      (labels w).card = ∑ i, max 1 (copies w i).card ∧
      (∀ i e, e ∈ T i → e.1 ≠ e.2) ∧
      (∀ i, Expansion (copies w i) (T i) (1/10) 20) ∧
      (∀ x y, y ∈ G.adj x ↔ y.val ∈ adjacent T x.val) ∧
      (∀ x y, G.fixed x y = true ↔ matched x.val = matched y.val) ∧
      1 ≤ t ∧ t ≤ k ∧
      ∀ (K : Type) [RCLike K] (n r : ℕ), 0 < r → ∀ (X : Fin k → Block K n r),
        (∀ i, (X i)ᴴ * X i = 1) →
        (∀ i j, i ≠ j → 0 < B i j → (X i)ᴴ * X j = 0) →
        (let Z : Frames K n (fun _ : ↥(labels w) => r) := fun v => X v.val.1
         ((n:ℝ) = r*t → gramCost G Z 0 = n) ∧
         ∀ A : ℝ, 0 ≤ A → (n:ℝ) ≤ A*r*t → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
           (r:ℝ)*window t ε/(1+24*4000*20) ≤ (gramCost G Z ε:ℝ) ∧
             (gramCost G Z ε:ℝ) ≤ (A+173)*r*window t ε) := by
  obtain ⟨w, T, G, hw, hN, hT, _, hs⟩ := oriented_graph hk hb hi hd hd' ht
  exact ⟨w, T, G, hw, hN, hT, hs⟩

end BoundaryDomains.Bounds.Weighted
