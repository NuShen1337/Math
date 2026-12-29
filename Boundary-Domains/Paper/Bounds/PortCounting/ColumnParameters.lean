import Paper.Bounds.PortCounting.WeightedParameters
import Paper.Bounds.Bridge.FixedDistance

/-! # Original weights and the number of vertices in the column graph -/

noncomputable section
namespace BoundaryDomains.Bounds.Port

open Matrix Finset Worst Anchor Bridge Weighted
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {r m n k : ℕ} {G : Test V 2 21} {H : Test (V × Fin r) (2*r) (2*r-1+20)}
variable {x : V → Block ℝ n r} {g : V × Fin r → Space m} {Φ e a t : ℝ}
variable {B : Block ℝ k k} {d : ℝ} {w : Fin k → Fin k → ℕ}
  {T : Fin k → Finset (CopyIndex k × CopyIndex k)}

theorem fixed_weighted_columns {A : ℝ} (hk : 0 < k) (hr : 0 < r) (hb : B.PosSemidef)
    (hi : ∀ i j, ∃ l : ℕ, (l:ℝ) = B i j)
    (hd : ∀ i, ∑ j, B i j = d) (hd' : 0 < d) (ht : t = (k:ℝ)*d/B.trace)
    (X : Fin k → Block ℝ n r) (hX : ∀ i, (X i)ᴴ * X i = 1)
    (hM : ∀ i j, i ≠ j → 0 < B i j → (X i)ᴴ * X j = 0)
    (hA : 0 ≤ A) (hn : (n:ℝ) ≤ A*r*t) (hΦ : 1 < Φ) :
    ∃ (w : Fin k → Fin k → ℕ) (T : Fin k → Finset (CopyIndex k × CopyIndex k))
      (F : Test (↥(labels w)) 2 21)
      (J : Test (↥(labels w) × Fin r) (2*r) (2*r-1+20)),
      (∀ i j, (w i j:ℝ) = B i j - (if i = j then B i i else 0)) ∧
      (∀ i e, e ∈ T i → e.1 ≠ e.2) ∧
      (∀ i, Expansion (copies w i) (T i) (1/10) 20) ∧
      (∀ x y, y ∈ F.adj x ↔ y.val ∈ adjacent T x.val) ∧
      (∀ x y, F.fixed x y = true ↔ matched x.val = matched y.val) ∧
      (Fintype.card ↥(labels w):ℝ) = ∑ i, max 1 (d-B i i) ∧
      ((matchingEdges F).card:ℝ) = ((k:ℝ)*d-B.trace)/2 ∧
      (Fintype.card (↥(labels w) × Fin r):ℝ) = (r:ℝ) * ∑ i, max 1 (d-B i i) ∧
      (∀ u, (J.adj u).card ≤ 2*r-1+20 ∧ (J.group u).card ≤ 2*r) ∧
      let Y : ↥(labels w) → Block ℝ n r := fun u => X u.val.1
      lifts F J ∧ (∀ u, (Bridge.soft J u).card ≤ 20) ∧
      (∀ u, (neighbors J (width Φ) u).card ≤ 2*width Φ*(2*r-1+20+1)-1) ∧
      (∃ (b : ℕ) (Z : (↥(labels w) × Fin r) → Bridge.Label (width Φ) → Space b),
        (∀ u i j, ‖Z u i-Z u j‖^2 = within (width Φ) (height Φ) i j) ∧
        (∀ u v, u ≠ v → ∀ i j, ‖Z u i-Z v j‖^2 =
          between (height Φ) (targetGram (splitFrame Y) u v) i.1 j.1) ∧
        ∀ u v i j, (u,i) ≠ (v,j) → 1 ≤ ‖Z u i-Z v j‖^2 ∧ ‖Z u i-Z v j‖^2 ≤ Φ^2) ∧
      ∀ e : ℝ, 0 ≤ e → e ≤ 1 →
        let D := dimSet J Y Φ e
        let a := factor (width Φ) 20 (height Φ)
        sInf D ∈ D ∧ (r:ℝ)*window t e / ((12/height Φ)*(1+24*4000*20)) ≤ (sInf D:ℕ) ∧
          (sInf D:ℕ) ≤ ((A+173)/a+(2*(width Φ:ℝ)+40)*22)*r*window t e := by
  obtain ⟨w,T,F,hw,hT,hx,hG,hf,_,hsize,_,hmatch,_⟩ := graph_parameters hk hb hi hd hd' ht
  have hs := soft_degree hx hG hf
  obtain ⟨J,hl⟩ := build_lift r hs
  let Y : ↥(labels w) → Block ℝ n r := fun u => X u.val.1
  obtain ⟨Z,hZ⟩ := original_points hΦ (unit_columns (x := Y) (fun _ => hX _))
  refine ⟨w,T,F,J,hw,hT,hx,hG,hf,hsize,hmatch,?_,fun u => ⟨J.degree u,J.size u⟩,
    hl,soft_count hl hs,neighbor_degree J,⟨_,Z,hZ⟩,
    fun e he he' => weighted_metric hk hr hb hd hd' ht hw hT hx hG hf hl hX hM hA hn hΦ he he'⟩
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,hsize,mul_comm]

end BoundaryDomains.Bounds.Port
