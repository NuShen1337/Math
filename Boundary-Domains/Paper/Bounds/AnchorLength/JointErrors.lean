import Paper.Bounds.Anchors.JointConversion
import Paper.Bounds.AnchorLength.LengthMinima

/-! # One anchor system for the squared and relative error comparisons -/

noncomputable section
namespace BoundaryDomains.Bounds.Anchor

open Module Finset
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} [Fintype V] {E : V → V → Prop} {M : V → V → ℝ}
variable {d χ : ℕ} {ζ Φ : ℝ}

theorem both_error_models (c : V → Fin χ) (hχ : 0 < χ)
    (hz : 0 < ζ) (hΦ : ζ ≤ min 1 (Φ^2-1)/8)
    (h0 : ∀ v, ¬E v v)
    (g : V → Space d) (hg : ∀ v, ‖g v‖ = 1)
    (hm : ∀ v w, E v w → ⟪g v,g w⟫_ℝ = M v w) :
    ∃ (B : ℕ) (A : Chart V B) (b : ℝ) (Y : Points V B (B+d)),
      0 < b ∧ b^2 = ζ/4 ∧ (1+ζ)/ζ ≤ (B:ℝ) ∧
      (B:ℝ) ≤ (32/(b^2/(1+ζ))^2)*χ*Real.log (2+Fintype.card V) ∧
      Anchored A b Y ∧ AllDistances Φ Y ∧
      (∀ v w, E v w → ∀ i j, change A b Y (M v w) v w i j = 0) ∧
      ∀ s : V → V → Bool × Bool,
        (∀ δ : V → V → ℝ, (∀ v w, E v w → 0 ≤ δ v w) →
          (∀ m, m ∈ pointOrders A b E M (scale b δ) s ↔ B ≤ m ∧ m-B ∈ gramOrders E M δ) ∧
          sInf (pointOrders A b E M (scale b δ) s) = B + sInf (gramOrders E M δ)) ∧
        ∀ ε : V → V → ℝ, (∀ v w, E v w → ε v w ∈ Set.Icc (0:ℝ) 1) →
          B + sInf (gramOrders E M (fun v w => 3*Φ^2*ε v w/(2*b^2))) ≤
            sInf (lengthOrders A b E M ε s) ∧
          sInf (lengthOrders A b E M ε s) ≤
            B + sInf (gramOrders E M (fun v w => ε v w/(2*b^2))) := by
  obtain ⟨B,A,b,Y,hb,hb',hl,hu,hy,ha,he,hs⟩ := joint_conversion c hχ hz hΦ g hg hm
  refine ⟨B,A,b,Y,hb,hb',hl,hu,hy,ha,he,fun s => ⟨hs s,?_⟩⟩
  intro ε hε
  refine relative_minima hb g hg hm hε ?_
  intro v w hv
  have hne : v ≠ w := fun h => h0 w (h ▸ hv)
  rw [← sub_eq_zero.mp (he v w hv (s v w).1 (s v w).2)]
  exact ha.2.2 v w _ _ (fun h => hne (congrArg Prod.fst h))

end BoundaryDomains.Bounds.Anchor
