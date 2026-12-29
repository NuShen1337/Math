import Paper.Bounds.Bridge.PortGraph
import Theoretical.Bounds.PortTests.LiftColumns

/-! # Lower and upper estimates on the column graph -/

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

theorem scalar_lower (hk : 0 < k) (hr : 0 < r) (hb : B.PosSemidef)
    (hd : ∀ i, ∑ j, B i j = d) (hd' : 0 < d) (ht : t = (k:ℝ)*d/B.trace)
    (hw : ∀ i j, (w i j:ℝ) = B i j - (if i = j then B i i else 0)) (he : 0 ≤ e)
    (hT : ∀ i e, e ∈ T i → e.1 ≠ e.2)
    (hx : ∀ i, Expansion (copies w i) (T i) (1/10) 20)
    (hG : ∀ u v, v ∈ F.adj u ↔ v.val ∈ adjacent T u.val)
    (hf : ∀ u v, F.fixed u v = true ↔ matched u.val = matched v.val)
    (hl : lifts F J) (hX : ∀ i, (X i)ᴴ * X i = 1)
    (hM : ∀ i j, i ≠ j → 0 < B i j → (X i)ᴴ * X j = 0)
    (hm : m ∈ innerOrders J (targetGram (splitFrame (fun u => X u.val.1))) (tolerance J e)) :
    (r:ℝ)*window t e/(1+24*4000*20) ≤ m := by
  obtain ⟨g,hg⟩ := hm
  obtain ⟨htr,ht',_⟩ := parameter hk hb hd hd' hw ht
  apply (weighted_scale ht ht' htr he).trans
  refine rows_lower hk hr hb hd hd' hw he hT hx hG hf (bundle g)
    (bundle_ortho hl (fun _ => hX _) hg) ?_ ?_
  · intro u v hv heq
    apply diagonal_trace hl he hg hv
    simp only [heq,hX]
  · intro u v hv hh hn
    unfold cross
    rw [bundle_hard hl hg hv hh]
    apply hM _ _ hn
    have hu : (0:ℝ) < w u.val.1 v.val.1 := by exact_mod_cast matched_positive hG u v hv hn
    simpa [hw,hn] using hu

theorem scalar_upper {A : ℝ} (hr : 0 < r) (ht : 1 ≤ t) (hl : lifts F J)
    (hX : ∀ i, (X i)ᴴ * X i = 1) (hA : 0 ≤ A) (hn : (n:ℝ) ≤ A*r*t)
    (he : 0 ≤ e) (he' : e ≤ 1) :
    ((sInf (innerOrders J (targetGram (splitFrame (fun u => X u.val.1))) (tolerance J e)):ℕ):ℝ)
      ≤ (A+173)*r*window t e := by
  have h := frame_to_scalar (x := fun u => X u.val.1) hl (fun _ => hX _) he
  exact (Nat.cast_le.mpr (Nat.sInf_le h)).trans (matching_upper F _
    (fun _ => hX _) hr hA hn ht he he')

end BoundaryDomains.Bounds.Port
