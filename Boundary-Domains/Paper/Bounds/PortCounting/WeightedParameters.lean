import Paper.Bounds.PortCounting.PortSizes
import Paper.Bounds.Weights.WeightedInstance

/-! # Counts and dimension bounds on the same weighted test -/

noncomputable section
namespace BoundaryDomains.Bounds.Weighted

open Matrix Finset Worst
open scoped Matrix Classical

variable {k : ℕ} {B : Block ℝ k k} {d : ℝ}
  {w : Fin k → Fin k → ℕ} {T : Fin k → Finset (CopyIndex k × CopyIndex k)}
  {G : Test (↥(labels w)) 2 21}

theorem weighted_row (hd : ∀ i, ∑ j, B i j = d)
    (hw : ∀ i j, (w i j:ℝ) = B i j - (if i = j then B i i else 0)) (i : Fin k) :
    ((row w i).card:ℝ) = max 1 (d-B i i) := by
  rw [row_count,Nat.cast_max,Nat.cast_one,copy_row hd hw]

theorem matching_multiplicity (hb : B.PosSemidef)
    (hw : ∀ i j, (w i j:ℝ) = B i j - (if i = j then B i i else 0))
    (hG : ∀ x y, y ∈ G.adj x ↔ y.val ∈ adjacent T x.val)
    (hf : ∀ x y, G.fixed x y = true ↔ matched x.val = matched y.val)
    (i j : Fin k) (hij : i < j) :
    (((matchingEdges G).filter fun e => rowPair e = (i,j)).card:ℝ) = B i j := by
  rw [matching_fibre (symm_weights hb hw).2 hG hf,ite_eq_left hij,hw,ite_eq_right hij.ne,sub_zero]

theorem graph_parameters {t : ℝ} (hk : 0 < k) (hb : B.PosSemidef)
    (hi : ∀ i j, ∃ l : ℕ, (l:ℝ) = B i j)
    (hd : ∀ i, ∑ j, B i j = d) (hd' : 0 < d)
    (ht : t = (k:ℝ)*d/B.trace) :
    ∃ (w : Fin k → Fin k → ℕ) (T : Fin k → Finset (CopyIndex k × CopyIndex k))
      (G : Test (↥(labels w)) 2 21),
      (∀ i j, (w i j:ℝ) = B i j - (if i = j then B i i else 0)) ∧
      (∀ i e, e ∈ T i → e.1 ≠ e.2) ∧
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
      1 ≤ t ∧ t ≤ k ∧
      ∀ (K : Type) [RCLike K] (n r : ℕ), 0 < r → ∀ (X : Fin k → Block K n r),
        (∀ i, (X i)ᴴ * X i = 1) →
        (∀ i j, i ≠ j → 0 < B i j → (X i)ᴴ * X j = 0) →
        (let Z : Frames K n (fun _ : ↥(labels w) => r) := fun v => X v.val.1
         ((n:ℝ) = r*t → gramCost G Z 0 = n) ∧
         ∀ A : ℝ, 0 ≤ A → (n:ℝ) ≤ A*r*t → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
           (r:ℝ)*window t ε/(1+24*4000*20) ≤ (gramCost G Z ε:ℝ) ∧
             (gramCost G Z ε:ℝ) ≤ (A+173)*r*window t ε) := by
  obtain ⟨w,T,G,hw,_,hT,hx,hG,hf,hrest⟩ := fixed_graph hk hb hi hd hd' ht
  exact ⟨w,T,G,hw,hT,hx,hG,hf,weighted_row hd hw,label_total hd hw,
    matching_multiplicity hb hw hG hf,matching_count hb hd hw hG hf,
    hard_rows hG hf,weighted_degrees hb hd hw hx hG hf,hrest⟩

end BoundaryDomains.Bounds.Weighted
