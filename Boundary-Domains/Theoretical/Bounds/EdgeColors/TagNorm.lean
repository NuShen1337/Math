import Theoretical.Bounds.EdgeColors.EdgeDiagonal
import Theoretical.Bounds.EdgeColors.TagCoordinates
import Theoretical.Bounds.EdgeColors.GreedyEdges

/-! # Exact norm and all tested inner products of the color corrections -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {p n m d s Δ χ q r : ℕ} {M δ ε : V → V → ℝ}
variable {G : Test V s Δ} {Φ h : ℝ}

variable [Fintype V] {u v : V} {c : ↥(edges G) → Fin q}

theorem tag_norm (hc : separates G c) (hd : deltaOK G δ) (hh : 0 ≤ h) (u : V) :
    ‖tag G δ h c u‖^2 = ∑ v ∈ soft G u, h * δ u v / 4 := by
  rw [tag_self hc]
  refine sum_bij (fun e _ => other e u) (fun _ he => other_mem he)
    (fun _ he _ hf h => other_inj he hf h) ?_ (fun _ he => amp_square hd hh he)
  intro v hv
  obtain ⟨e,he,he'⟩ := orient hv
  exact ⟨e,he,he'⟩

theorem tag_adjacent (hc : separates G c) (hd : deltaOK G δ) (hh : 0 ≤ h)
    (hv : v ∈ G.adj u) : ⟪tag G δ h c u,tag G δ h c v⟫_ℝ = -(h * δ u v / 4) := by
  have hn := adj_ne hv
  rw [tag_right]
  by_cases hs : G.fixed u v = true
  · rw [(hd u v hv).2.2 hs,mul_zero,zero_div,neg_zero]
    apply sum_eq_zero
    intro e he
    have hne : e ∉ incident G v := by
      intro hv'
      have hs' := other_mem he
      rw [(across hn he).mp hv'] at hs'
      exact Bool.false_ne_true ((soft_iff.mp hs').2.symm.trans hs)
    rw [tag_apply hc (.inr hv) e he,ite_eq_right hne,mul_zero]
  · obtain ⟨e,he,he'⟩ := orient (soft_iff.mpr ⟨hv,Bool.eq_false_iff.mpr hs⟩)
    have hv' := (across hn he).mpr he'
    rw [sum_eq_single_of_mem e he]
    · rw [tag_apply hc (.inr hv) e he,ite_eq_left hv',amp_across hn he hv',
        mul_neg,← sq,amp_square hd hh he,he']
    · intro f hf hne
      have hnf : f ∉ incident G v :=
        fun hx => hne (other_inj hf he (((across hn hf).mp hx).trans he'.symm))
      rw [tag_apply hc (.inr hv) f hf,ite_eq_right hnf,mul_zero]

theorem corrections (hd : deltaOK G δ) (hh : 0 ≤ h) (hr : ∀ u, (soft G u).card ≤ r)
    (hb : budget G δ ε h p) :
    ∃ Y : V → Space (2*(Δ+1)*r), (∀ u, ‖Y u‖^2 ≤ reserve p / 2) ∧
      ∀ u v, v ∈ G.adj u → ⟪Y u,Y v⟫_ℝ = -(h * δ u v / 4) := by
  obtain ⟨c,hc⟩ := edge_colors hr
  exact ⟨tag G δ h c,fun u => (tag_norm hc hd hh u).trans_le (hb.2 u),
    fun _ _ hv => tag_adjacent hc hd hh hv⟩

end BoundaryDomains.Bounds.Bridge
