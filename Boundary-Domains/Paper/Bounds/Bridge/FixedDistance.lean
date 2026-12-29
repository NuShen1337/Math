import Paper.Bounds.Bridge.WeightedMetric

/-! # One input graph and one set of lengths at every accuracy -/

noncomputable section
namespace BoundaryDomains.Bounds.Port

open Matrix Finset Worst Anchor Bridge Weighted
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {r m n k : ℕ} {G : Test V 2 21} {H : Test (V × Fin r) (2*r) (2*r-1+20)}
variable {x : V → Block ℝ n r} {g : V × Fin r → Space m} {Φ e a t : ℝ}
variable {B : Block ℝ k k} {d : ℝ} {w : Fin k → Fin k → ℕ}
  {T : Fin k → Finset (CopyIndex k × CopyIndex k)}

theorem fixed_distance {A : ℝ} (hk : 0 < k) (hr : 0 < r) (hb : B.PosSemidef)
    (hi : ∀ i j, ∃ l : ℕ, (l:ℝ) = B i j)
    (hd : ∀ i, ∑ j, B i j = d) (hd' : 0 < d) (ht : t = (k:ℝ)*d/B.trace)
    (X : Fin k → Block ℝ n r) (hX : ∀ i, (X i)ᴴ * X i = 1)
    (hM : ∀ i j, i ≠ j → 0 < B i j → (X i)ᴴ * X j = 0)
    (hA : 0 ≤ A) (hn : (n:ℝ) ≤ A*r*t) (hΦ : 1 < Φ) :
    ∃ (w : Fin k → Fin k → ℕ) (F : Test (↥(labels w)) 2 21)
      (J : Test (↥(labels w) × Fin r) (2*r) (2*r-1+20)),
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
  obtain ⟨w,T,F,hw,_,hT,hx,hG,hf,_⟩ := fixed_graph hk hb hi hd hd' ht
  have hs := soft_degree hx hG hf
  obtain ⟨J,hl⟩ := build_lift r hs
  let Y : ↥(labels w) → Block ℝ n r := fun u => X u.val.1
  obtain ⟨Z,hZ⟩ := original_points hΦ (unit_columns (x := Y) (fun _ => hX _))
  exact ⟨w,F,J,hl,soft_count hl hs,neighbor_degree J,⟨_,Z,hZ⟩,
    fun e he he' => weighted_metric hk hr hb hd hd' ht hw hT hx hG hf hl hX hM hA hn hΦ he he'⟩

end BoundaryDomains.Bounds.Port
