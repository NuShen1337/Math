import Paper.Bounds.PortCounting.ColumnParameters
import Theoretical.Bounds.PortTests.WidthDegree
import Paper.Bounds.Sparse.OrdinaryEdges

/-! # One distance test for each supplied collection of internal graphs -/

noncomputable section
namespace BoundaryDomains.Bounds.Port

open Matrix Finset Worst Anchor Bridge Weighted
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {r m n k : ℕ} {G : Test V 2 21} {H : Test (V × Fin r) (2*r) (2*r-1+20)}
variable {x : V → Block ℝ n r} {g : V × Fin r → Space m} {Φ e a t : ℝ}
variable {B : Block ℝ k k} {d : ℝ} {w : Fin k → Fin k → ℕ}
  {T : Fin k → Finset (CopyIndex k × CopyIndex k)}

theorem distance_from_cuts (hk : 0 < k) (hr : 0 < r) (hb : B.PosSemidef)
    (hd : ∀ i, ∑ j, B i j = d) (hd' : 0 < d) (ht : t = (k:ℝ)*d/B.trace)
    (w : Fin k → Fin k → ℕ)
    (hw : ∀ i j, (w i j:ℝ) = B i j - (if i = j then B i i else 0))
    (T : Fin k → Finset (CopyIndex k × CopyIndex k))
    (ha : ∀ i e, e ∈ T i → e.1 ∈ copies w i ∧ e.2 ∈ copies w i)
    (hne : ∀ i e, e ∈ T i → e.1 ≠ e.2)
    (hdeg : ∀ i, ∀ x ∈ copies w i,
      (((T i).filter fun e => e.1 = x ∨ e.2 = x).card : ℝ) ≤ 20)
    (hcut : ∀ i, ∀ U ⊆ copies w i, 2 * U.card ≤ (copies w i).card →
      (1/10:ℝ) * U.card ≤ (((T i).filter fun e => ¬ (e.1 ∈ U ↔ e.2 ∈ U)).card : ℝ))
    (hΦ : 1 < Φ) :
    ∃ (F : Test (↥(labels w)) 2 21)
      (J : Test (↥(labels w) × Fin r) (2*r) (2*r-1+20)),
      (∀ x y, y ∈ F.adj x ↔ y.val ∈ adjacent T x.val) ∧
      (∀ x y, F.fixed x y = true ↔ matched x.val = matched y.val) ∧
      lifts F J ∧ (∀ u, (Bridge.soft J u).card ≤ 20) ∧
      (∀ u, 2*width Φ*r - 1 ≤ (neighbors J (width Φ) u).card ∧
        (neighbors J (width Φ) u).card ≤ 2*width Φ*(2*r+20)-1) ∧
      ∀ (n : ℕ) (A : ℝ) (X : Fin k → Block ℝ n r),
      (∀ i, (X i)ᴴ * X i = 1) →
      (∀ i j, i ≠ j → 0 < B i j → (X i)ᴴ * X j = 0) →
      0 ≤ A → (n:ℝ) ≤ A*r*t →
      let Y : ↥(labels w) → Block ℝ n r := fun u => X u.val.1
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
  have hx (i) : Expansion (copies w i) (T i) (1/10) 20 :=
    expansion_from_cuts (by norm_num) (by norm_num) (ha i) (hne i) (hdeg i) (hcut i)
  obtain ⟨F,hG,hf⟩ := test_graph w hx
  have hs := soft_degree hx hG hf
  obtain ⟨J,hl⟩ := build_lift r hs
  refine ⟨F,J,hG,hf,hl,soft_count hl hs,?_,?_⟩
  · intro u
    have hlower := (width_degree hl u).2
    have hupper := neighbor_degree J u
    rw [show 2*r-1+20+1 = 2*r+20 by omega] at hupper
    exact ⟨by omega,hupper⟩
  intro N A X hX hM hA hn
  let Y : ↥(labels w) → Block ℝ N r := fun u => X u.val.1
  obtain ⟨Z,hZ⟩ := original_points hΦ (unit_columns (x := Y) (fun _ => hX _))
  exact ⟨⟨_,Z,hZ⟩,fun e he he' =>
    weighted_metric hk hr hb hd hd' ht hw hne hx hG hf hl hX hM hA hn hΦ he he'⟩

end BoundaryDomains.Bounds.Port
