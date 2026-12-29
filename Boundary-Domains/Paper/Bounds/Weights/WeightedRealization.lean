import Paper.Bounds.PortCounting.WeightedParameters
import Paper.Bounds.PortEstimates.LabelDegree

/-! # One port graph for the projection certificate and the entire Gram cost curve -/

noncomputable section
namespace BoundaryDomains.Bounds.Weighted

open Finset Filter Topology
open scoped Classical ComplexOrder

open Matrix Worst
open scoped Matrix Matrix.Norms.L2Operator
variable {k : ℕ} {B : Block ℝ k k} {d t : ℝ}

/-- In III 8.1 a single choice realizes the counts, the projection
inequality and the full cost estimate. All tolerances come after the graph. -/
theorem realized_graph (hk : 0 < k) (hb : B.PosSemidef)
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
      (∀ i, ((row w i).card:ℝ) = max 1 (d-B i i)) ∧
      (Fintype.card ↥(labels w):ℝ) = ∑ i, max 1 (d-B i i) ∧
      (∀ i j, i < j → (((matchingEdges G).filter fun e => rowPair e = (i,j)).card:ℝ) = B i j) ∧
      ((matchingEdges G).card:ℝ) = ((k:ℝ)*d-B.trace)/2 ∧
      (∀ x y, y ∈ G.adj x → (G.fixed x y = true ↔ x.val.1 ≠ y.val.1)) ∧
      (∀ x, (G.adj x).card ≤ 21 ∧ (G.group x).card ≤ 2 ∧ (Bridge.soft G x).card ≤ 20 ∧
        (hardNeighbors G x).card = (if B x.val.1 x.val.1 < d then 1 else 0) ∧
        (G.adj x = ∅ ↔ B x.val.1 x.val.1 = d)) ∧
      (∀ i, ∀ x ∈ copies w i,
        (((T i).filter fun e => e.1 = x ∨ e.2 = x).card : ℝ) ≤ 20) ∧
      (∀ i, Poincare (copies w i) (T i) 4000) ∧
      1 ≤ t ∧ t ≤ k ∧
      (∀ (K : Type) [RCLike K] (m r : ℕ), 0 < r →
        ∀ (κ ξ : ℝ), 0 ≤ κ → 0 ≤ ξ → ∀ P : ↥(labels w) → Block K m m,
        (∀ x, IsProjection (P x) ∧ (P x).rank = r) →
        (∀ x y : ↥(labels w), x.val.1 = y.val.1 → (x.val.2,y.val.2) ∈ T x.val.1 →
          energy (P x-P y) ≤ (r:ℝ)*κ) →
        (∀ x y : ↥(labels w), x.val.1 ≠ y.val.1 → mate x.val = y.val →
          pair (P x) (P y) ≤ (r:ℝ)*ξ) →
        (r:ℝ)*k*d/(B.trace + ((k:ℝ)*d - B.trace)*(6*(4000*20*κ)+3*ξ)) ≤ m) ∧
      ∀ (K : Type) [RCLike K] (n r : ℕ), 0 < r → ∀ (X : Fin k → Block K n r),
        (∀ i, (X i)ᴴ * X i = 1) →
        (∀ i j, i ≠ j → 0 < B i j → (X i)ᴴ * X j = 0) →
        (let Z : Frames K n (fun _ : ↥(labels w) => r) := fun v => X v.val.1
         ((n:ℝ) = r*t → gramCost G Z 0 = n) ∧
         ∀ A : ℝ, (n:ℝ) ≤ A*r*t → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
           (r:ℝ)*window t ε/(1+24*4000*20) ≤ (gramCost G Z ε:ℝ) ∧
             (gramCost G Z ε:ℝ) ≤ (A+173)*r*window t ε) := by
  obtain ⟨w,T,G,hw,hN,hT,ho,hx,hG,hf,h₁,h₂,hm⟩ := oriented_graph hk hb hi hd hd' ht
  have hdeg (i) (x) (h : x ∈ copies w i) :
      (((T i).filter fun e => e.1 = x ∨ e.2 = x).card : ℝ) ≤ 20 :=
    (incident_card (hT i) x).ge.trans ((hx i).degree x h)
  have hs (i) : Poincare (copies w i) (T i) 4000 := by
    have h := (hx i).poincare
    norm_num at h
    exact h
  refine ⟨w,T,G,hw,hN,hT,ho,hx,hG,hf,weighted_row hd hw,label_total hd hw,
    matching_multiplicity hb hw hG hf,matching_count hb hd hw hG hf,
    hard_rows hG hf,weighted_degrees hb hd hw hx hG hf,hdeg,hs,h₁,h₂,?_,?_⟩
  · intro K _ m r hr κ ξ hκ hξ P hp hin hout
    refine label_degree hk hr hb hd hd' hw (by norm_num) (by norm_num) hκ hξ
      (fun i => (hx i).endpoints) hT (fun i _ => hs i) hdeg P hp hin ?_
    intro x y hxy he
    simpa only [pair, (hp x).1.hermitian] using hout x y hxy he
  · intro K _ n r hr X hX ho
    obtain ⟨hz, hcost⟩ := hm K n r hr X hX ho
    refine ⟨hz, fun A hn => ?_⟩
    have ha : 0 ≤ A := by
      have ht' : 0 < t := zero_lt_one.trans_le h₁
      apply le_of_mul_le_mul_right _ (show 0 < (r:ℝ)*t by positivity)
      rw [zero_mul, ← mul_assoc]
      exact (Nat.cast_nonneg n).trans hn
    exact hcost A ha hn

theorem certified_graph (hk : 0 < k) (hb : B.PosSemidef)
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
      (∀ (K : Type) [RCLike K] (m r : ℕ), 0 < r →
        ∀ (κ ξ : ℝ), 0 ≤ κ → 0 ≤ ξ → ∀ P : ↥(labels w) → Block K m m,
        (∀ x, IsProjection (P x) ∧ (P x).rank = r) →
        (∀ x y : ↥(labels w), x.val.1 = y.val.1 → (x.val.2,y.val.2) ∈ T x.val.1 →
          energy (P x-P y) ≤ (r:ℝ)*κ) →
        (∀ x y : ↥(labels w), x.val.1 ≠ y.val.1 → mate x.val = y.val →
          pair (P x) (P y) ≤ (r:ℝ)*ξ) →
        (r:ℝ)*k*d/(B.trace + ((k:ℝ)*d - B.trace)*(6*(4000*20*κ)+3*ξ)) ≤ m) ∧
      ∀ (K : Type) [RCLike K] (n r : ℕ), 0 < r → ∀ (X : Fin k → Block K n r),
        (∀ i, (X i)ᴴ * X i = 1) →
        (∀ i j, i ≠ j → 0 < B i j → (X i)ᴴ * X j = 0) →
        (let Z : Frames K n (fun _ : ↥(labels w) => r) := fun v => X v.val.1
         ((n:ℝ) = r*t → gramCost G Z 0 = n) ∧
         ∀ A : ℝ, 0 ≤ A → (n:ℝ) ≤ A*r*t → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
           (r:ℝ)*window t ε/(1+24*4000*20) ≤ (gramCost G Z ε:ℝ) ∧
             (gramCost G Z ε:ℝ) ≤ (A+173)*r*window t ε) := by
  obtain ⟨w,T,G,hw,hN,hT,_,hx,hG,hf,_,_,_,_,_,_,_,_,h₁,h₂,hp,hm⟩ :=
    realized_graph hk hb hi hd hd' ht
  refine ⟨w,T,G,hw,hN,hT,hx,hG,hf,h₁,h₂,hp,?_⟩
  intro K _ n r hr X hX ho
  obtain ⟨hz, hcost⟩ := hm K n r hr X hX ho
  exact ⟨hz, fun A _ hn => hcost A hn⟩

end BoundaryDomains.Bounds.Weighted
