import Paper.Bounds.Anchors.EveryPair
import Paper.Bounds.Anchors.AnchorScale
import Paper.Bounds.Anchors.ExactSubtraction

/-! # One bounded-aspect input realizes the dimension shift for all tolerances -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {E : V → V → Prop} {M δ : V → V → ℝ} {s : V → V → Bool × Bool}
variable {B m n d : ℕ} {b : ℝ}

variable {L χ : ℕ} {u α : ℝ}

variable {ζ Φ : ℝ}

theorem joint_conversion [Fintype V] (c : V → Fin χ) (hχ : 0 < χ)
    (hz : 0 < ζ) (hΦ : ζ ≤ min 1 (Φ^2-1)/8)
    (g : V → Space d) (hg : ∀ v, ‖g v‖ = 1)
    (hm : ∀ v w, E v w → ⟪g v,g w⟫_ℝ = M v w) :
    ∃ (B : ℕ) (A : Chart V B) (b : ℝ) (Y : Points V B (B+d)),
      0 < b ∧ b^2 = ζ/4 ∧ (1+ζ)/ζ ≤ (B:ℝ) ∧
      (B:ℝ) ≤ (32/(b^2/(1+ζ))^2)*χ*Real.log (2+Fintype.card V) ∧
      Anchored A b Y ∧ AllDistances Φ Y ∧
      (∀ v w, E v w → ∀ i j, change A b Y (M v w) v w i j = 0) ∧
      ∀ (s : V → V → Bool × Bool) (δ : V → V → ℝ), (∀ v w, E v w → 0 ≤ δ v w) →
        (∀ m, m ∈ pointOrders A b E M (scale b δ) s ↔ B ≤ m ∧ m-B ∈ gramOrders E M δ) ∧
        sInf (pointOrders A b E M (scale b δ) s) = B + sInf (gramOrders E M δ) := by
  let α := Real.sqrt ((1+ζ)/2)
  let b := Real.sqrt (ζ/4)
  have hα : 0 < α := by unfold α;positivity
  have hb : 0 < b := by unfold b;positivity
  have ha : α^2 = (1+ζ)/2 := Real.sq_sqrt (by positivity)
  have hb' : b^2 = ζ/4 := Real.sq_sqrt (by positivity)
  obtain ⟨B,a,t,hB,hs,h,_,_,_,_,A,hA,ht⟩ := labels_simplex c hχ hz hα ha hb' rfl
  obtain ⟨Y,hy,hf,he⟩ := aspect_input h hz hΦ ha hα hb' rfl hB hg hA ht
  refine ⟨B,A,b,Y,hb,hb',hB,hs,hy,hf,?_,fun s δ hδ => exact_subtraction A s hb g hg hm hδ⟩
  intro v w hv i j
  rw [change,he,hm v w hv,sub_self]

end BoundaryDomains.Bounds.Anchor
