import Paper.Bounds.Bridge.TraceCost
import Theoretical.Bounds.PortTests.ScaleCosts
import Paper.Bounds.Bridge.BridgeBounds

/-! # The matching constants at every tolerance on the same column tests -/

noncomputable section
namespace BoundaryDomains.Bounds.Port

open Matrix Finset Worst Anchor Bridge Weighted
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {r m n k : ℕ} {G : Test V 2 21} {H : Test (V × Fin r) (2*r) (2*r-1+20)}
variable {x : V → Block ℝ n r} {g : V × Fin r → Space m} {Φ e a t : ℝ}
variable {B : Block ℝ k k} {d : ℝ} {w : Fin k → Fin k → ℕ}
  {T : Fin k → Finset (CopyIndex k × CopyIndex k)}

variable {F : Test (↥(labels w)) 2 21}
  {J : Test (↥(labels w) × Fin r) (2*r) (2*r-1+20)} {X : Fin k → Block ℝ n r}

theorem weighted_metric {A : ℝ} (hk : 0 < k) (hr : 0 < r) (hb : B.PosSemidef)
    (hd : ∀ i, ∑ j, B i j = d) (hd' : 0 < d) (ht : t = (k:ℝ)*d/B.trace)
    (hw : ∀ i j, (w i j:ℝ) = B i j - (if i = j then B i i else 0))
    (hT : ∀ i e, e ∈ T i → e.1 ≠ e.2)
    (hx : ∀ i, Expansion (copies w i) (T i) (1/10) 20)
    (hG : ∀ u v, v ∈ F.adj u ↔ v.val ∈ adjacent T u.val)
    (hf : ∀ u v, F.fixed u v = true ↔ matched u.val = matched v.val)
    (hl : lifts F J) (hX : ∀ i, (X i)ᴴ * X i = 1)
    (hM : ∀ i j, i ≠ j → 0 < B i j → (X i)ᴴ * X j = 0)
    (hA : 0 ≤ A) (hn : (n:ℝ) ≤ A*r*t) (hΦ : 1 < Φ) (he : 0 ≤ e) (he' : e ≤ 1) :
    let D := dimSet J (fun u => X u.val.1) Φ e
    let a := factor (width Φ) 20 (height Φ)
    sInf D ∈ D ∧ (r:ℝ)*window t e / ((12/height Φ)*(1+24*4000*20)) ≤ (sInf D:ℕ) ∧
      (sInf D:ℕ) ≤ ((A+173)/a+(2*(width Φ:ℝ)+40)*22)*r*window t e := by
  intro D a
  let Y : ↥(labels w) → Block ℝ n r := fun u => X u.val.1
  have hu := unit_columns (x := Y) (fun _ => hX _)
  have ht' := (parameter hk hb hd hd' hw ht).2.1
  have hs := soft_count hl (soft_degree hx hG hf)
  obtain ⟨c,hc⟩ := vertex_colors J
  obtain ⟨ha,ha',hm,_,hup⟩ := common_scale hΦ hu (error_valid J he)
    (fun u v _ => error_small J he' u v) hs c hc
  obtain ⟨hh,hh',_⟩ := height_bounds hΦ
  refine ⟨hm,?_,?_⟩
  · have hi := read_orders (width_bounds hΦ).1 hh hh' (target_bound hu)
      (error_valid J he) (fun u v _ => error_small J he' u v) hm
    rw [read_tolerance] at hi
    exact reduce_lower ht' he hh hh' (scalar_lower hk hr hb hd hd' ht hw
      (by positivity) hT hx hG hf hl hX hM hi)
  · rw [scale_tolerance] at hup
    exact reduce_upper hr ht' he he' (by positivity : 0 ≤ A+173) ha ha' (width Φ)
      (scalar_upper hr ht' hl hX hA hn (mul_nonneg ha.le he)
        ((mul_le_of_le_one_left he ha').trans he')) hup

end BoundaryDomains.Bounds.Port
