import Paper.Bounds.Bridge.UpperPoints
import Paper.Bounds.Bridge.LowerGram
import Paper.Bounds.Bridge.ReservePoints
import Theoretical.Bounds.EdgeColors.ScalarBudget

/-! # Both minima are attained and satisfy the common-scale inequality -/

noncomputable section
namespace BoundaryDomains.Bounds.Bridge

open Module Finset Anchor Worst
open scoped RealInnerProductSpace InnerProductSpace Classical

variable {V : Type} {p n m d s Δ χ q r : ℕ} {M δ ε : V → V → ℝ}
variable {G : Test V s Δ} {Φ h : ℝ}

variable {x : V → Space n}

theorem input_gram (hx : ∀ v, ‖x v‖ = 1) (hd : deltaOK G δ) :
    n ∈ innerOrders G (targetGram x) δ := by
  refine ⟨x,hx,fun u v hv => ?_⟩
  simpa [targetGram] using (hd u v hv).1

variable [Fintype V]

theorem common_bounds (hΦ : 1 < Φ) (hx : ∀ v, ‖x v‖ = 1)
    (he : deltaOK G ε) (he' : ∀ u v, v ∈ G.adj u → ε u v ≤ 1)
    (hd : deltaOK G δ) (hr : ∀ u, (soft G u).card ≤ r)
    (hb : budget G δ ε (height Φ) (width Φ))
    (c : V → Fin χ) (hc : ∀ u v, v ∈ G.adj u → c u ≠ c v) :
    let D := distances G (targetGram x) ε (width Φ) (height Φ)
    let L := innerOrders G (targetGram x) (readError (height Φ) ε)
    let U := innerOrders G (targetGram x) δ
    sInf D ∈ D ∧ sInf L ≤ sInf D ∧ sInf D ≤ sInf U + 2*width Φ*χ + 2*(Δ+1)*r := by
  intro D L U
  obtain ⟨hh,hh',_⟩ := height_bounds hΦ
  obtain ⟨hp,ht⟩ := width_bounds hΦ
  have hu : sInf U ∈ U := Nat.sInf_mem ⟨n,input_gram hx hd⟩
  have hD : sInf U + 2*width Φ*χ + 2*(Δ+1)*r ∈ D :=
    raise_orders hp hh.le ht (target_bound hx) hd hr hb c hc hu
  have hd' : sInf D ∈ D := Nat.sInf_mem ⟨_,hD⟩
  have hl : sInf D ∈ L := read_orders hp hh hh' (target_bound hx) he he' hd'
  exact ⟨hd',Nat.sInf_le hl,Nat.sInf_le hD⟩

theorem common_scale (hΦ : 1 < Φ) (hx : ∀ v, ‖x v‖ = 1)
    (he : deltaOK G ε) (he' : ∀ u v, v ∈ G.adj u → ε u v ≤ 1)
    (hr : ∀ u, (soft G u).card ≤ r)
    (c : V → Fin χ) (hc : ∀ u v, v ∈ G.adj u → c u ≠ c v) :
    let a := factor (width Φ) r (height Φ)
    let D := distances G (targetGram x) ε (width Φ) (height Φ)
    let L := innerOrders G (targetGram x) (readError (height Φ) ε)
    let U := innerOrders G (targetGram x) (fun u v => a * ε u v)
    0 < a ∧ a ≤ 1 ∧ sInf D ∈ D ∧ sInf L ≤ sInf D ∧
      sInf D ≤ sInf U + 2*width Φ*χ + 2*(Δ+1)*r := by
  obtain ⟨hh,hh',_⟩ := height_bounds hΦ
  have hp : 0 < width Φ := lt_trans Nat.zero_lt_one (width_bounds hΦ).1
  have ha := factor_pos hp hh r
  exact ⟨ha,factor_le _ _ _,common_bounds hΦ hx he he' (rescale_ok he ha.le)
    hr (scaled_budget he he' hp hh hh' hr) c hc⟩

end BoundaryDomains.Bounds.Bridge
